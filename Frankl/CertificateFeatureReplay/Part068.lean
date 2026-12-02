import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part068
import Frankl.CertificateFeatureReplay.Part066
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2176_0_0j0 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t0
private theorem n2176_0_0j1 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t1
private theorem n2176_0_0j2 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t2
private theorem n2176_0_0j3 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t3
private theorem n2176_0_0j5 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t5
private theorem n2176_0_0j6 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2176_0_0v (fun _ => activeSpan123) n2176_0_0t6
private theorem n2176_0_0j7 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t7
private theorem n2176_0_0j8 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t8
private theorem n2176_0_0j9 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2176_0_0v (by simp) n2176_0_0t9
private theorem n2176_0_0j4 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2176_valid endpointValue2177_valid endpointPass2176_4
private theorem n2176_0_0j10 : SpanFeatureComponent (atomOwner ⟨2176,by decide⟩) 123 (⟨16178203,26214400,by decide,by decide⟩ : ℚ) (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2176_valid endpointValue2177_valid endpointPass2176_10
theorem atomReplay2176 : Numerics.SpanFeatureBounds (atomOwner ⟨2176,by decide⟩) (atomSpan ⟨2176,by decide⟩) (atomLeft ⟨2176,by decide⟩) (atomRight ⟨2176,by decide⟩) := by
  have hs : atomSpan ⟨2176,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2176,by decide⟩ = (⟨16178203,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2176,by decide⟩ = (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2176_0_0j0
  · exact n2176_0_0j1
  · exact n2176_0_0j2
  · exact n2176_0_0j3
  · exact n2176_0_0j4
  · exact n2176_0_0j5
  · exact n2176_0_0j6
  · exact n2176_0_0j7
  · exact n2176_0_0j8
  · exact n2176_0_0j9
  · exact n2176_0_0j10
private theorem n2177_0_0j0 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t0
private theorem n2177_0_0j1 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t1
private theorem n2177_0_0j2 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t2
private theorem n2177_0_0j3 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t3
private theorem n2177_0_0j5 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t5
private theorem n2177_0_0j6 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2177_0_0v (fun _ => activeSpan123) n2177_0_0t6
private theorem n2177_0_0j7 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t7
private theorem n2177_0_0j8 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t8
private theorem n2177_0_0j9 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2177_0_0v (by simp) n2177_0_0t9
private theorem n2177_0_0j4 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2177_valid endpointValue2178_valid endpointPass2177_4
private theorem n2177_0_0j10 : SpanFeatureComponent (atomOwner ⟨2177,by decide⟩) 123 (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2177_valid endpointValue2178_valid endpointPass2177_10
theorem atomReplay2177 : Numerics.SpanFeatureBounds (atomOwner ⟨2177,by decide⟩) (atomSpan ⟨2177,by decide⟩) (atomLeft ⟨2177,by decide⟩) (atomRight ⟨2177,by decide⟩) := by
  have hs : atomSpan ⟨2177,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2177,by decide⟩ = (⟨27956373371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2177,by decide⟩ = (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2177_0_0j0
  · exact n2177_0_0j1
  · exact n2177_0_0j2
  · exact n2177_0_0j3
  · exact n2177_0_0j4
  · exact n2177_0_0j5
  · exact n2177_0_0j6
  · exact n2177_0_0j7
  · exact n2177_0_0j8
  · exact n2177_0_0j9
  · exact n2177_0_0j10
private theorem n2178_0_0j0 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t0
private theorem n2178_0_0j1 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t1
private theorem n2178_0_0j2 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t2
private theorem n2178_0_0j3 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t3
private theorem n2178_0_0j5 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t5
private theorem n2178_0_0j6 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2178_0_0v (fun _ => activeSpan123) n2178_0_0t6
private theorem n2178_0_0j7 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t7
private theorem n2178_0_0j8 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t8
private theorem n2178_0_0j9 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2178_0_0v (by simp) n2178_0_0t9
private theorem n2178_0_0j4 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2178_valid endpointValue2179_valid endpointPass2178_4
private theorem n2178_0_0j10 : SpanFeatureComponent (atomOwner ⟨2178,by decide⟩) 123 (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2178_valid endpointValue2179_valid endpointPass2178_10
theorem atomReplay2178 : Numerics.SpanFeatureBounds (atomOwner ⟨2178,by decide⟩) (atomSpan ⟨2178,by decide⟩) (atomLeft ⟨2178,by decide⟩) (atomRight ⟨2178,by decide⟩) := by
  have hs : atomSpan ⟨2178,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2178,by decide⟩ = (⟨3494601521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2178,by decide⟩ = (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2178_0_0j0
  · exact n2178_0_0j1
  · exact n2178_0_0j2
  · exact n2178_0_0j3
  · exact n2178_0_0j4
  · exact n2178_0_0j5
  · exact n2178_0_0j6
  · exact n2178_0_0j7
  · exact n2178_0_0j8
  · exact n2178_0_0j9
  · exact n2178_0_0j10
private theorem n2179_0_0j0 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t0
private theorem n2179_0_0j1 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t1
private theorem n2179_0_0j2 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t2
private theorem n2179_0_0j3 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t3
private theorem n2179_0_0j5 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t5
private theorem n2179_0_0j6 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2179_0_0v (fun _ => activeSpan123) n2179_0_0t6
private theorem n2179_0_0j7 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t7
private theorem n2179_0_0j8 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t8
private theorem n2179_0_0j9 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2179_0_0v (by simp) n2179_0_0t9
private theorem n2179_0_0j4 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2179_valid endpointValue2180_valid endpointPass2179_4
private theorem n2179_0_0j10 : SpanFeatureComponent (atomOwner ⟨2179,by decide⟩) 123 (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) (⟨853201,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2179_valid endpointValue2180_valid endpointPass2179_10
theorem atomReplay2179 : Numerics.SpanFeatureBounds (atomOwner ⟨2179,by decide⟩) (atomSpan ⟨2179,by decide⟩) (atomLeft ⟨2179,by decide⟩) (atomRight ⟨2179,by decide⟩) := by
  have hs : atomSpan ⟨2179,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2179,by decide⟩ = (⟨1035453747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2179,by decide⟩ = (⟨853201,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2179_0_0j0
  · exact n2179_0_0j1
  · exact n2179_0_0j2
  · exact n2179_0_0j3
  · exact n2179_0_0j4
  · exact n2179_0_0j5
  · exact n2179_0_0j6
  · exact n2179_0_0j7
  · exact n2179_0_0j8
  · exact n2179_0_0j9
  · exact n2179_0_0j10
private theorem n2180_0_0j0 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t0
private theorem n2180_0_0j1 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t1
private theorem n2180_0_0j2 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t2
private theorem n2180_0_0j3 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t3
private theorem n2180_0_0j5 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t5
private theorem n2180_0_0j6 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2180_0_0v (fun _ => activeSpan123) n2180_0_0t6
private theorem n2180_0_0j7 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t7
private theorem n2180_0_0j8 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t8
private theorem n2180_0_0j9 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2180_0_0v (by simp) n2180_0_0t9
private theorem n2180_0_0j4 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2180_valid endpointValue2181_valid endpointPass2180_4
private theorem n2180_0_0j10 : SpanFeatureComponent (atomOwner ⟨2180,by decide⟩) 123 (⟨853201,1382400,by decide,by decide⟩ : ℚ) (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2180_valid endpointValue2181_valid endpointPass2180_10
theorem atomReplay2180 : Numerics.SpanFeatureBounds (atomOwner ⟨2180,by decide⟩) (atomSpan ⟨2180,by decide⟩) (atomLeft ⟨2180,by decide⟩) (atomRight ⟨2180,by decide⟩) := by
  have hs : atomSpan ⟨2180,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2180,by decide⟩ = (⟨853201,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2180,by decide⟩ = (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2180_0_0j0
  · exact n2180_0_0j1
  · exact n2180_0_0j2
  · exact n2180_0_0j3
  · exact n2180_0_0j4
  · exact n2180_0_0j5
  · exact n2180_0_0j6
  · exact n2180_0_0j7
  · exact n2180_0_0j8
  · exact n2180_0_0j9
  · exact n2180_0_0j10
private theorem n2181_0_0j0 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t0
private theorem n2181_0_0j1 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t1
private theorem n2181_0_0j2 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t2
private theorem n2181_0_0j3 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t3
private theorem n2181_0_0j5 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t5
private theorem n2181_0_0j6 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2181_0_0v (fun _ => activeSpan123) n2181_0_0t6
private theorem n2181_0_0j7 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t7
private theorem n2181_0_0j8 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t8
private theorem n2181_0_0j9 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2181_0_0v (by simp) n2181_0_0t9
private theorem n2181_0_0j4 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2181_valid endpointValue2182_valid endpointPass2181_4
private theorem n2181_0_0j10 : SpanFeatureComponent (atomOwner ⟨2181,by decide⟩) 123 (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) (⟨129437821,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2181_valid endpointValue2182_valid endpointPass2181_10
theorem atomReplay2181 : Numerics.SpanFeatureBounds (atomOwner ⟨2181,by decide⟩) (atomSpan ⟨2181,by decide⟩) (atomLeft ⟨2181,by decide⟩) (atomRight ⟨2181,by decide⟩) := by
  have hs : atomSpan ⟨2181,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2181,by decide⟩ = (⟨27958129759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2181,by decide⟩ = (⟨129437821,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2181_0_0j0
  · exact n2181_0_0j1
  · exact n2181_0_0j2
  · exact n2181_0_0j3
  · exact n2181_0_0j4
  · exact n2181_0_0j5
  · exact n2181_0_0j6
  · exact n2181_0_0j7
  · exact n2181_0_0j8
  · exact n2181_0_0j9
  · exact n2181_0_0j10
private theorem n2182_0_0j0 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t0
private theorem n2182_0_0j1 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t1
private theorem n2182_0_0j2 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t2
private theorem n2182_0_0j3 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t3
private theorem n2182_0_0j5 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t5
private theorem n2182_0_0j6 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2182_0_0v (fun _ => activeSpan123) n2182_0_0t6
private theorem n2182_0_0j7 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t7
private theorem n2182_0_0j8 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t8
private theorem n2182_0_0j9 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2182_0_0v (by simp) n2182_0_0t9
private theorem n2182_0_0j4 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2182_valid endpointValue2183_valid endpointPass2182_4
private theorem n2182_0_0j10 : SpanFeatureComponent (atomOwner ⟨2182,by decide⟩) 123 (⟨129437821,209715200,by decide,by decide⟩ : ℚ) (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2182_valid endpointValue2183_valid endpointPass2182_10
theorem atomReplay2182 : Numerics.SpanFeatureBounds (atomOwner ⟨2182,by decide⟩) (atomSpan ⟨2182,by decide⟩) (atomLeft ⟨2182,by decide⟩) (atomRight ⟨2182,by decide⟩) := by
  have hs : atomSpan ⟨2182,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2182,by decide⟩ = (⟨129437821,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2182,by decide⟩ = (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2182_0_0j0
  · exact n2182_0_0j1
  · exact n2182_0_0j2
  · exact n2182_0_0j3
  · exact n2182_0_0j4
  · exact n2182_0_0j5
  · exact n2182_0_0j6
  · exact n2182_0_0j7
  · exact n2182_0_0j8
  · exact n2182_0_0j9
  · exact n2182_0_0j10
private theorem n2183_0_0j0 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t0
private theorem n2183_0_0j1 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t1
private theorem n2183_0_0j2 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t2
private theorem n2183_0_0j3 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t3
private theorem n2183_0_0j5 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t5
private theorem n2183_0_0j6 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2183_0_0v (fun _ => activeSpan123) n2183_0_0t6
private theorem n2183_0_0j7 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t7
private theorem n2183_0_0j8 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t8
private theorem n2183_0_0j9 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2183_0_0v (by simp) n2183_0_0t9
private theorem n2183_0_0j4 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2183_valid endpointValue2184_valid endpointPass2183_4
private theorem n2183_0_0j10 : SpanFeatureComponent (atomOwner ⟨2183,by decide⟩) 123 (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) (⟨436866391,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2183_valid endpointValue2184_valid endpointPass2183_10
theorem atomReplay2183 : Numerics.SpanFeatureBounds (atomOwner ⟨2183,by decide⟩) (atomSpan ⟨2183,by decide⟩) (atomLeft ⟨2183,by decide⟩) (atomRight ⟨2183,by decide⟩) := by
  have hs : atomSpan ⟨2183,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2183,by decide⟩ = (⟨27959009093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2183,by decide⟩ = (⟨436866391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2183_0_0j0
  · exact n2183_0_0j1
  · exact n2183_0_0j2
  · exact n2183_0_0j3
  · exact n2183_0_0j4
  · exact n2183_0_0j5
  · exact n2183_0_0j6
  · exact n2183_0_0j7
  · exact n2183_0_0j8
  · exact n2183_0_0j9
  · exact n2183_0_0j10
private theorem n2184_0_0j0 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t0
private theorem n2184_0_0j1 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t1
private theorem n2184_0_0j2 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t2
private theorem n2184_0_0j3 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t3
private theorem n2184_0_0j5 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t5
private theorem n2184_0_0j6 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2184_0_0v (fun _ => activeSpan123) n2184_0_0t6
private theorem n2184_0_0j7 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t7
private theorem n2184_0_0j8 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t8
private theorem n2184_0_0j9 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2184_0_0v (by simp) n2184_0_0t9
private theorem n2184_0_0j4 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2184_valid endpointValue2185_valid endpointPass2184_4
private theorem n2184_0_0j10 : SpanFeatureComponent (atomOwner ⟨2184,by decide⟩) 123 (⟨436866391,707788800,by decide,by decide⟩ : ℚ) (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2184_valid endpointValue2185_valid endpointPass2184_10
theorem atomReplay2184 : Numerics.SpanFeatureBounds (atomOwner ⟨2184,by decide⟩) (atomSpan ⟨2184,by decide⟩) (atomLeft ⟨2184,by decide⟩) (atomRight ⟨2184,by decide⟩) := by
  have hs : atomSpan ⟨2184,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2184,by decide⟩ = (⟨436866391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2184,by decide⟩ = (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2184_0_0j0
  · exact n2184_0_0j1
  · exact n2184_0_0j2
  · exact n2184_0_0j3
  · exact n2184_0_0j4
  · exact n2184_0_0j5
  · exact n2184_0_0j6
  · exact n2184_0_0j7
  · exact n2184_0_0j8
  · exact n2184_0_0j9
  · exact n2184_0_0j10
private theorem n2185_0_0j0 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t0
private theorem n2185_0_0j1 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t1
private theorem n2185_0_0j2 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t2
private theorem n2185_0_0j3 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t3
private theorem n2185_0_0j5 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t5
private theorem n2185_0_0j6 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2185_0_0v (fun _ => activeSpan123) n2185_0_0t6
private theorem n2185_0_0j7 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t7
private theorem n2185_0_0j8 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t8
private theorem n2185_0_0j9 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2185_0_0v (by simp) n2185_0_0t9
private theorem n2185_0_0j4 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2185_valid endpointValue2186_valid endpointPass2185_4
private theorem n2185_0_0j10 : SpanFeatureComponent (atomOwner ⟨2185,by decide⟩) 123 (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2185_valid endpointValue2186_valid endpointPass2185_10
theorem atomReplay2185 : Numerics.SpanFeatureBounds (atomOwner ⟨2185,by decide⟩) (atomSpan ⟨2185,by decide⟩) (atomLeft ⟨2185,by decide⟩) (atomRight ⟨2185,by decide⟩) := by
  have hs : atomSpan ⟨2185,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2185,by decide⟩ = (⟨1035551449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2185,by decide⟩ = (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2185_0_0j0
  · exact n2185_0_0j1
  · exact n2185_0_0j2
  · exact n2185_0_0j3
  · exact n2185_0_0j4
  · exact n2185_0_0j5
  · exact n2185_0_0j6
  · exact n2185_0_0j7
  · exact n2185_0_0j8
  · exact n2185_0_0j9
  · exact n2185_0_0j10
private theorem n2186_0_0j0 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t0
private theorem n2186_0_0j1 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t1
private theorem n2186_0_0j2 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t2
private theorem n2186_0_0j3 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t3
private theorem n2186_0_0j5 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t5
private theorem n2186_0_0j6 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2186_0_0v (fun _ => activeSpan123) n2186_0_0t6
private theorem n2186_0_0j7 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t7
private theorem n2186_0_0j8 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t8
private theorem n2186_0_0j9 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2186_0_0v (by simp) n2186_0_0t9
private theorem n2186_0_0j4 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2186_valid endpointValue2187_valid endpointPass2186_4
private theorem n2186_0_0j10 : SpanFeatureComponent (atomOwner ⟨2186,by decide⟩) 123 (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2186_valid endpointValue2187_valid endpointPass2186_10
theorem atomReplay2186 : Numerics.SpanFeatureBounds (atomOwner ⟨2186,by decide⟩) (atomSpan ⟨2186,by decide⟩) (atomLeft ⟨2186,by decide⟩) (atomRight ⟨2186,by decide⟩) := by
  have hs : atomSpan ⟨2186,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2186,by decide⟩ = (⟨3495041173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2186,by decide⟩ = (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2186_0_0j0
  · exact n2186_0_0j1
  · exact n2186_0_0j2
  · exact n2186_0_0j3
  · exact n2186_0_0j4
  · exact n2186_0_0j5
  · exact n2186_0_0j6
  · exact n2186_0_0j7
  · exact n2186_0_0j8
  · exact n2186_0_0j9
  · exact n2186_0_0j10
private theorem n2187_0_0j0 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t0
private theorem n2187_0_0j1 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t1
private theorem n2187_0_0j2 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t2
private theorem n2187_0_0j3 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t3
private theorem n2187_0_0j5 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t5
private theorem n2187_0_0j6 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2187_0_0v (fun _ => activeSpan123) n2187_0_0t6
private theorem n2187_0_0j7 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t7
private theorem n2187_0_0j8 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t8
private theorem n2187_0_0j9 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2187_0_0v (by simp) n2187_0_0t9
private theorem n2187_0_0j4 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2187_valid endpointValue2188_valid endpointPass2187_4
private theorem n2187_0_0j10 : SpanFeatureComponent (atomOwner ⟨2187,by decide⟩) 123 (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) (⟨2022657,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2187_valid endpointValue2188_valid endpointPass2187_10
theorem atomReplay2187 : Numerics.SpanFeatureBounds (atomOwner ⟨2187,by decide⟩) (atomSpan ⟨2187,by decide⟩) (atomLeft ⟨2187,by decide⟩) (atomRight ⟨2187,by decide⟩) := by
  have hs : atomSpan ⟨2187,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2187,by decide⟩ = (⟨27960769801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2187,by decide⟩ = (⟨2022657,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2187_0_0j0
  · exact n2187_0_0j1
  · exact n2187_0_0j2
  · exact n2187_0_0j3
  · exact n2187_0_0j4
  · exact n2187_0_0j5
  · exact n2187_0_0j6
  · exact n2187_0_0j7
  · exact n2187_0_0j8
  · exact n2187_0_0j9
  · exact n2187_0_0j10
private theorem n2188_0_0j0 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t0
private theorem n2188_0_0j1 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t1
private theorem n2188_0_0j2 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t2
private theorem n2188_0_0j3 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t3
private theorem n2188_0_0j5 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t5
private theorem n2188_0_0j6 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2188_0_0v (fun _ => activeSpan123) n2188_0_0t6
private theorem n2188_0_0j7 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t7
private theorem n2188_0_0j8 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t8
private theorem n2188_0_0j9 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2188_0_0v (by simp) n2188_0_0t9
private theorem n2188_0_0j4 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2188_valid endpointValue2189_valid endpointPass2188_4
private theorem n2188_0_0j10 : SpanFeatureComponent (atomOwner ⟨2188,by decide⟩) 123 (⟨2022657,3276800,by decide,by decide⟩ : ℚ) (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2188_valid endpointValue2189_valid endpointPass2188_10
theorem atomReplay2188 : Numerics.SpanFeatureBounds (atomOwner ⟨2188,by decide⟩) (atomSpan ⟨2188,by decide⟩) (atomLeft ⟨2188,by decide⟩) (atomRight ⟨2188,by decide⟩) := by
  have hs : atomSpan ⟨2188,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2188,by decide⟩ = (⟨2022657,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2188,by decide⟩ = (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2188_0_0j0
  · exact n2188_0_0j1
  · exact n2188_0_0j2
  · exact n2188_0_0j3
  · exact n2188_0_0j4
  · exact n2188_0_0j5
  · exact n2188_0_0j6
  · exact n2188_0_0j7
  · exact n2188_0_0j8
  · exact n2188_0_0j9
  · exact n2188_0_0j10
private theorem n2189_0_0j0 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t0
private theorem n2189_0_0j1 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t1
private theorem n2189_0_0j2 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t2
private theorem n2189_0_0j3 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t3
private theorem n2189_0_0j5 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t5
private theorem n2189_0_0j6 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2189_0_0v (fun _ => activeSpan123) n2189_0_0t6
private theorem n2189_0_0j7 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t7
private theorem n2189_0_0j8 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t8
private theorem n2189_0_0j9 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2189_0_0v (by simp) n2189_0_0t9
private theorem n2189_0_0j4 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2189_valid endpointValue2190_valid endpointPass2189_4
private theorem n2189_0_0j10 : SpanFeatureComponent (atomOwner ⟨2189,by decide⟩) 123 (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2189_valid endpointValue2190_valid endpointPass2189_10
theorem atomReplay2189 : Numerics.SpanFeatureBounds (atomOwner ⟨2189,by decide⟩) (atomSpan ⟨2189,by decide⟩) (atomLeft ⟨2189,by decide⟩) (atomRight ⟨2189,by decide⟩) := by
  have hs : atomSpan ⟨2189,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2189,by decide⟩ = (⟨27961651079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2189,by decide⟩ = (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2189_0_0j0
  · exact n2189_0_0j1
  · exact n2189_0_0j2
  · exact n2189_0_0j3
  · exact n2189_0_0j4
  · exact n2189_0_0j5
  · exact n2189_0_0j6
  · exact n2189_0_0j7
  · exact n2189_0_0j8
  · exact n2189_0_0j9
  · exact n2189_0_0j10
private theorem n2190_0_0j0 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t0
private theorem n2190_0_0j1 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t1
private theorem n2190_0_0j2 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t2
private theorem n2190_0_0j3 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t3
private theorem n2190_0_0j5 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t5
private theorem n2190_0_0j6 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2190_0_0v (fun _ => activeSpan123) n2190_0_0t6
private theorem n2190_0_0j7 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t7
private theorem n2190_0_0j8 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t8
private theorem n2190_0_0j9 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2190_0_0v (by simp) n2190_0_0t9
private theorem n2190_0_0j4 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2190_valid endpointValue2191_valid endpointPass2190_4
private theorem n2190_0_0j10 : SpanFeatureComponent (atomOwner ⟨2190,by decide⟩) 123 (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2190_valid endpointValue2191_valid endpointPass2190_10
theorem atomReplay2190 : Numerics.SpanFeatureBounds (atomOwner ⟨2190,by decide⟩) (atomSpan ⟨2190,by decide⟩) (atomLeft ⟨2190,by decide⟩) (atomRight ⟨2190,by decide⟩) := by
  have hs : atomSpan ⟨2190,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2190,by decide⟩ = (⟨3495261491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2190,by decide⟩ = (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2190_0_0j0
  · exact n2190_0_0j1
  · exact n2190_0_0j2
  · exact n2190_0_0j3
  · exact n2190_0_0j4
  · exact n2190_0_0j5
  · exact n2190_0_0j6
  · exact n2190_0_0j7
  · exact n2190_0_0j8
  · exact n2190_0_0j9
  · exact n2190_0_0j10
private theorem n2191_0_0j0 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t0
private theorem n2191_0_0j1 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t1
private theorem n2191_0_0j2 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t2
private theorem n2191_0_0j3 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t3
private theorem n2191_0_0j5 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t5
private theorem n2191_0_0j6 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2191_0_0v (fun _ => activeSpan123) n2191_0_0t6
private theorem n2191_0_0j7 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t7
private theorem n2191_0_0j8 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t8
private theorem n2191_0_0j9 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2191_0_0v (by simp) n2191_0_0t9
private theorem n2191_0_0j4 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2191_valid endpointValue2192_valid endpointPass2191_4
private theorem n2191_0_0j10 : SpanFeatureComponent (atomOwner ⟨2191,by decide⟩) 123 (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) (⟨436921469,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2191_valid endpointValue2192_valid endpointPass2191_10
theorem atomReplay2191 : Numerics.SpanFeatureBounds (atomOwner ⟨2191,by decide⟩) (atomSpan ⟨2191,by decide⟩) (atomLeft ⟨2191,by decide⟩) (atomRight ⟨2191,by decide⟩) := by
  have hs : atomSpan ⟨2191,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2191,by decide⟩ = (⟨1035649367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2191,by decide⟩ = (⟨436921469,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2191_0_0j0
  · exact n2191_0_0j1
  · exact n2191_0_0j2
  · exact n2191_0_0j3
  · exact n2191_0_0j4
  · exact n2191_0_0j5
  · exact n2191_0_0j6
  · exact n2191_0_0j7
  · exact n2191_0_0j8
  · exact n2191_0_0j9
  · exact n2191_0_0j10
private theorem n2192_0_0j0 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t0
private theorem n2192_0_0j1 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t1
private theorem n2192_0_0j2 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t2
private theorem n2192_0_0j3 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t3
private theorem n2192_0_0j5 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t5
private theorem n2192_0_0j6 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2192_0_0v (fun _ => activeSpan123) n2192_0_0t6
private theorem n2192_0_0j7 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t7
private theorem n2192_0_0j8 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t8
private theorem n2192_0_0j9 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2192_0_0v (by simp) n2192_0_0t9
private theorem n2192_0_0j4 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2192_valid endpointValue2193_valid endpointPass2192_4
private theorem n2192_0_0j10 : SpanFeatureComponent (atomOwner ⟨2192,by decide⟩) 123 (⟨436921469,707788800,by decide,by decide⟩ : ℚ) (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2192_valid endpointValue2193_valid endpointPass2192_10
theorem atomReplay2192 : Numerics.SpanFeatureBounds (atomOwner ⟨2192,by decide⟩) (atomSpan ⟨2192,by decide⟩) (atomLeft ⟨2192,by decide⟩) (atomRight ⟨2192,by decide⟩) := by
  have hs : atomSpan ⟨2192,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2192,by decide⟩ = (⟨436921469,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2192,by decide⟩ = (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2192_0_0j0
  · exact n2192_0_0j1
  · exact n2192_0_0j2
  · exact n2192_0_0j3
  · exact n2192_0_0j4
  · exact n2192_0_0j5
  · exact n2192_0_0j6
  · exact n2192_0_0j7
  · exact n2192_0_0j8
  · exact n2192_0_0j9
  · exact n2192_0_0j10
private theorem n2193_0_0j0 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t0
private theorem n2193_0_0j1 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t1
private theorem n2193_0_0j2 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t2
private theorem n2193_0_0j3 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t3
private theorem n2193_0_0j5 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t5
private theorem n2193_0_0j6 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2193_0_0v (fun _ => activeSpan123) n2193_0_0t6
private theorem n2193_0_0j7 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t7
private theorem n2193_0_0j8 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t8
private theorem n2193_0_0j9 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2193_0_0v (by simp) n2193_0_0t9
private theorem n2193_0_0j4 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2193_valid endpointValue2194_valid endpointPass2193_4
private theorem n2193_0_0j10 : SpanFeatureComponent (atomOwner ⟨2193,by decide⟩) 123 (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) (⟨129462299,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2193_valid endpointValue2194_valid endpointPass2193_10
theorem atomReplay2193 : Numerics.SpanFeatureBounds (atomOwner ⟨2193,by decide⟩) (atomSpan ⟨2193,by decide⟩) (atomLeft ⟨2193,by decide⟩) (atomRight ⟨2193,by decide⟩) := by
  have hs : atomSpan ⟨2193,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2193,by decide⟩ = (⟨27963415243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2193,by decide⟩ = (⟨129462299,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2193_0_0j0
  · exact n2193_0_0j1
  · exact n2193_0_0j2
  · exact n2193_0_0j3
  · exact n2193_0_0j4
  · exact n2193_0_0j5
  · exact n2193_0_0j6
  · exact n2193_0_0j7
  · exact n2193_0_0j8
  · exact n2193_0_0j9
  · exact n2193_0_0j10
private theorem n2194_0_0j0 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t0
private theorem n2194_0_0j1 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t1
private theorem n2194_0_0j2 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t2
private theorem n2194_0_0j3 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t3
private theorem n2194_0_0j5 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t5
private theorem n2194_0_0j6 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2194_0_0v (fun _ => activeSpan123) n2194_0_0t6
private theorem n2194_0_0j7 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t7
private theorem n2194_0_0j8 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t8
private theorem n2194_0_0j9 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2194_0_0v (by simp) n2194_0_0t9
private theorem n2194_0_0j4 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2194_valid endpointValue2195_valid endpointPass2194_4
private theorem n2194_0_0j10 : SpanFeatureComponent (atomOwner ⟨2194,by decide⟩) 123 (⟨129462299,209715200,by decide,by decide⟩ : ℚ) (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2194_valid endpointValue2195_valid endpointPass2194_10
theorem atomReplay2194 : Numerics.SpanFeatureBounds (atomOwner ⟨2194,by decide⟩) (atomSpan ⟨2194,by decide⟩) (atomLeft ⟨2194,by decide⟩) (atomRight ⟨2194,by decide⟩) := by
  have hs : atomSpan ⟨2194,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2194,by decide⟩ = (⟨129462299,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2194,by decide⟩ = (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2194_0_0j0
  · exact n2194_0_0j1
  · exact n2194_0_0j2
  · exact n2194_0_0j3
  · exact n2194_0_0j4
  · exact n2194_0_0j5
  · exact n2194_0_0j6
  · exact n2194_0_0j7
  · exact n2194_0_0j8
  · exact n2194_0_0j9
  · exact n2194_0_0j10
private theorem n2195_0_0j0 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t0
private theorem n2195_0_0j1 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t1
private theorem n2195_0_0j2 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t2
private theorem n2195_0_0j3 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t3
private theorem n2195_0_0j5 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t5
private theorem n2195_0_0j6 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2195_0_0v (fun _ => activeSpan123) n2195_0_0t6
private theorem n2195_0_0j7 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t7
private theorem n2195_0_0j8 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t8
private theorem n2195_0_0j9 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2195_0_0v (by simp) n2195_0_0t9
private theorem n2195_0_0j4 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2195_valid endpointValue2196_valid endpointPass2195_4
private theorem n2195_0_0j10 : SpanFeatureComponent (atomOwner ⟨2195,by decide⟩) 123 (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) (⟨6827329,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2195_valid endpointValue2196_valid endpointPass2195_10
theorem atomReplay2195 : Numerics.SpanFeatureBounds (atomOwner ⟨2195,by decide⟩) (atomSpan ⟨2195,by decide⟩) (atomLeft ⟨2195,by decide⟩) (atomRight ⟨2195,by decide⟩) := by
  have hs : atomSpan ⟨2195,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2195,by decide⟩ = (⟨27964298033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2195,by decide⟩ = (⟨6827329,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2195_0_0j0
  · exact n2195_0_0j1
  · exact n2195_0_0j2
  · exact n2195_0_0j3
  · exact n2195_0_0j4
  · exact n2195_0_0j5
  · exact n2195_0_0j6
  · exact n2195_0_0j7
  · exact n2195_0_0j8
  · exact n2195_0_0j9
  · exact n2195_0_0j10
private theorem n2196_0_0j0 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t0
private theorem n2196_0_0j1 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t1
private theorem n2196_0_0j2 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t2
private theorem n2196_0_0j3 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t3
private theorem n2196_0_0j5 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t5
private theorem n2196_0_0j6 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2196_0_0v (fun _ => activeSpan123) n2196_0_0t6
private theorem n2196_0_0j7 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t7
private theorem n2196_0_0j8 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t8
private theorem n2196_0_0j9 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2196_0_0v (by simp) n2196_0_0t9
private theorem n2196_0_0j4 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2196_valid endpointValue2197_valid endpointPass2196_4
private theorem n2196_0_0j10 : SpanFeatureComponent (atomOwner ⟨2196,by decide⟩) 123 (⟨6827329,11059200,by decide,by decide⟩ : ℚ) (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2196_valid endpointValue2197_valid endpointPass2196_10
theorem atomReplay2196 : Numerics.SpanFeatureBounds (atomOwner ⟨2196,by decide⟩) (atomSpan ⟨2196,by decide⟩) (atomLeft ⟨2196,by decide⟩) (atomRight ⟨2196,by decide⟩) := by
  have hs : atomSpan ⟨2196,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2196,by decide⟩ = (⟨6827329,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2196,by decide⟩ = (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2196_0_0j0
  · exact n2196_0_0j1
  · exact n2196_0_0j2
  · exact n2196_0_0j3
  · exact n2196_0_0j4
  · exact n2196_0_0j5
  · exact n2196_0_0j6
  · exact n2196_0_0j7
  · exact n2196_0_0j8
  · exact n2196_0_0j9
  · exact n2196_0_0j10
private theorem n2197_0_0j0 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t0
private theorem n2197_0_0j1 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t1
private theorem n2197_0_0j2 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t2
private theorem n2197_0_0j3 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t3
private theorem n2197_0_0j5 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t5
private theorem n2197_0_0j6 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2197_0_0v (fun _ => activeSpan123) n2197_0_0t6
private theorem n2197_0_0j7 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t7
private theorem n2197_0_0j8 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t8
private theorem n2197_0_0j9 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2197_0_0v (by simp) n2197_0_0t9
private theorem n2197_0_0j4 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2197_valid endpointValue2198_valid endpointPass2197_4
private theorem n2197_0_0j10 : SpanFeatureComponent (atomOwner ⟨2197,by decide⟩) 123 (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2197_valid endpointValue2198_valid endpointPass2197_10
theorem atomReplay2197 : Numerics.SpanFeatureBounds (atomOwner ⟨2197,by decide⟩) (atomSpan ⟨2197,by decide⟩) (atomLeft ⟨2197,by decide⟩) (atomRight ⟨2197,by decide⟩) := by
  have hs : atomSpan ⟨2197,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2197,by decide⟩ = (⟨1035747453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2197,by decide⟩ = (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2197_0_0j0
  · exact n2197_0_0j1
  · exact n2197_0_0j2
  · exact n2197_0_0j3
  · exact n2197_0_0j4
  · exact n2197_0_0j5
  · exact n2197_0_0j6
  · exact n2197_0_0j7
  · exact n2197_0_0j8
  · exact n2197_0_0j9
  · exact n2197_0_0j10
private theorem n2198_0_0j0 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t0
private theorem n2198_0_0j1 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t1
private theorem n2198_0_0j2 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t2
private theorem n2198_0_0j3 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t3
private theorem n2198_0_0j5 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t5
private theorem n2198_0_0j6 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2198_0_0v (fun _ => activeSpan123) n2198_0_0t6
private theorem n2198_0_0j7 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t7
private theorem n2198_0_0j8 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t8
private theorem n2198_0_0j9 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2198_0_0v (by simp) n2198_0_0t9
private theorem n2198_0_0j4 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2198_valid endpointValue2199_valid endpointPass2198_4
private theorem n2198_0_0j10 : SpanFeatureComponent (atomOwner ⟨2198,by decide⟩) 123 (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2198_valid endpointValue2199_valid endpointPass2198_10
theorem atomReplay2198 : Numerics.SpanFeatureBounds (atomOwner ⟨2198,by decide⟩) (atomSpan ⟨2198,by decide⟩) (atomLeft ⟨2198,by decide⟩) (atomRight ⟨2198,by decide⟩) := by
  have hs : atomSpan ⟨2198,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2198,by decide⟩ = (⟨3495702871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2198,by decide⟩ = (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2198_0_0j0
  · exact n2198_0_0j1
  · exact n2198_0_0j2
  · exact n2198_0_0j3
  · exact n2198_0_0j4
  · exact n2198_0_0j5
  · exact n2198_0_0j6
  · exact n2198_0_0j7
  · exact n2198_0_0j8
  · exact n2198_0_0j9
  · exact n2198_0_0j10
private theorem n2199_0_0j0 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t0
private theorem n2199_0_0j1 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t1
private theorem n2199_0_0j2 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t2
private theorem n2199_0_0j3 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t3
private theorem n2199_0_0j5 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t5
private theorem n2199_0_0j6 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2199_0_0v (fun _ => activeSpan123) n2199_0_0t6
private theorem n2199_0_0j7 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t7
private theorem n2199_0_0j8 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t8
private theorem n2199_0_0j9 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2199_0_0v (by simp) n2199_0_0t9
private theorem n2199_0_0j4 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2199_valid endpointValue2200_valid endpointPass2199_4
private theorem n2199_0_0j10 : SpanFeatureComponent (atomOwner ⟨2199,by decide⟩) 123 (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) (⟨16184321,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2199_valid endpointValue2200_valid endpointPass2199_10
theorem atomReplay2199 : Numerics.SpanFeatureBounds (atomOwner ⟨2199,by decide⟩) (atomSpan ⟨2199,by decide⟩) (atomLeft ⟨2199,by decide⟩) (atomRight ⟨2199,by decide⟩) := by
  have hs : atomSpan ⟨2199,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2199,by decide⟩ = (⟨27966064789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2199,by decide⟩ = (⟨16184321,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2199_0_0j0
  · exact n2199_0_0j1
  · exact n2199_0_0j2
  · exact n2199_0_0j3
  · exact n2199_0_0j4
  · exact n2199_0_0j5
  · exact n2199_0_0j6
  · exact n2199_0_0j7
  · exact n2199_0_0j8
  · exact n2199_0_0j9
  · exact n2199_0_0j10
private theorem n2200_0_0j0 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t0
private theorem n2200_0_0j1 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t1
private theorem n2200_0_0j2 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t2
private theorem n2200_0_0j3 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t3
private theorem n2200_0_0j5 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t5
private theorem n2200_0_0j6 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2200_0_0v (fun _ => activeSpan123) n2200_0_0t6
private theorem n2200_0_0j7 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t7
private theorem n2200_0_0j8 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t8
private theorem n2200_0_0j9 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2200_0_0v (by simp) n2200_0_0t9
private theorem n2200_0_0j4 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2200_valid endpointValue2201_valid endpointPass2200_4
private theorem n2200_0_0j10 : SpanFeatureComponent (atomOwner ⟨2200,by decide⟩) 123 (⟨16184321,26214400,by decide,by decide⟩ : ℚ) (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2200_valid endpointValue2201_valid endpointPass2200_10
theorem atomReplay2200 : Numerics.SpanFeatureBounds (atomOwner ⟨2200,by decide⟩) (atomSpan ⟨2200,by decide⟩) (atomLeft ⟨2200,by decide⟩) (atomRight ⟨2200,by decide⟩) := by
  have hs : atomSpan ⟨2200,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2200,by decide⟩ = (⟨16184321,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2200,by decide⟩ = (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2200_0_0j0
  · exact n2200_0_0j1
  · exact n2200_0_0j2
  · exact n2200_0_0j3
  · exact n2200_0_0j4
  · exact n2200_0_0j5
  · exact n2200_0_0j6
  · exact n2200_0_0j7
  · exact n2200_0_0j8
  · exact n2200_0_0j9
  · exact n2200_0_0j10
private theorem n2201_0_0j0 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t0
private theorem n2201_0_0j1 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t1
private theorem n2201_0_0j2 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t2
private theorem n2201_0_0j3 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t3
private theorem n2201_0_0j5 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t5
private theorem n2201_0_0j6 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2201_0_0v (fun _ => activeSpan123) n2201_0_0t6
private theorem n2201_0_0j7 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t7
private theorem n2201_0_0j8 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t8
private theorem n2201_0_0j9 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2201_0_0v (by simp) n2201_0_0t9
private theorem n2201_0_0j4 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2201_valid endpointValue2202_valid endpointPass2201_4
private theorem n2201_0_0j10 : SpanFeatureComponent (atomOwner ⟨2201,by decide⟩) 123 (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2201_valid endpointValue2202_valid endpointPass2201_10
theorem atomReplay2201 : Numerics.SpanFeatureBounds (atomOwner ⟨2201,by decide⟩) (atomSpan ⟨2201,by decide⟩) (atomLeft ⟨2201,by decide⟩) (atomRight ⟨2201,by decide⟩) := by
  have hs : atomSpan ⟨2201,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2201,by decide⟩ = (⟨27966948659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2201,by decide⟩ = (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2201_0_0j0
  · exact n2201_0_0j1
  · exact n2201_0_0j2
  · exact n2201_0_0j3
  · exact n2201_0_0j4
  · exact n2201_0_0j5
  · exact n2201_0_0j6
  · exact n2201_0_0j7
  · exact n2201_0_0j8
  · exact n2201_0_0j9
  · exact n2201_0_0j10
private theorem n2202_0_0j0 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t0
private theorem n2202_0_0j1 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t1
private theorem n2202_0_0j2 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t2
private theorem n2202_0_0j3 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t3
private theorem n2202_0_0j5 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t5
private theorem n2202_0_0j6 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2202_0_0v (fun _ => activeSpan123) n2202_0_0t6
private theorem n2202_0_0j7 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t7
private theorem n2202_0_0j8 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t8
private theorem n2202_0_0j9 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2202_0_0v (by simp) n2202_0_0t9
private theorem n2202_0_0j4 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2202_valid endpointValue2203_valid endpointPass2202_4
private theorem n2202_0_0j10 : SpanFeatureComponent (atomOwner ⟨2202,by decide⟩) 123 (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2202_valid endpointValue2203_valid endpointPass2202_10
theorem atomReplay2202 : Numerics.SpanFeatureBounds (atomOwner ⟨2202,by decide⟩) (atomSpan ⟨2202,by decide⟩) (atomLeft ⟨2202,by decide⟩) (atomRight ⟨2202,by decide⟩) := by
  have hs : atomSpan ⟨2202,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2202,by decide⟩ = (⟨3495923837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2202,by decide⟩ = (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2202_0_0j0
  · exact n2202_0_0j1
  · exact n2202_0_0j2
  · exact n2202_0_0j3
  · exact n2202_0_0j4
  · exact n2202_0_0j5
  · exact n2202_0_0j6
  · exact n2202_0_0j7
  · exact n2202_0_0j8
  · exact n2202_0_0j9
  · exact n2202_0_0j10
private theorem n2203_0_0j0 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t0
private theorem n2203_0_0j1 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t1
private theorem n2203_0_0j2 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t2
private theorem n2203_0_0j3 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t3
private theorem n2203_0_0j5 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t5
private theorem n2203_0_0j6 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2203_0_0v (fun _ => activeSpan123) n2203_0_0t6
private theorem n2203_0_0j7 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t7
private theorem n2203_0_0j8 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t8
private theorem n2203_0_0j9 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2203_0_0v (by simp) n2203_0_0t9
private theorem n2203_0_0j4 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2203_valid endpointValue2204_valid endpointPass2203_4
private theorem n2203_0_0j10 : SpanFeatureComponent (atomOwner ⟨2203,by decide⟩) 123 (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) (⟨54625537,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2203_valid endpointValue2204_valid endpointPass2203_10
theorem atomReplay2203 : Numerics.SpanFeatureBounds (atomOwner ⟨2203,by decide⟩) (atomSpan ⟨2203,by decide⟩) (atomLeft ⟨2203,by decide⟩) (atomRight ⟨2203,by decide⟩) := by
  have hs : atomSpan ⟨2203,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2203,by decide⟩ = (⟨1035845659,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2203,by decide⟩ = (⟨54625537,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2203_0_0j0
  · exact n2203_0_0j1
  · exact n2203_0_0j2
  · exact n2203_0_0j3
  · exact n2203_0_0j4
  · exact n2203_0_0j5
  · exact n2203_0_0j6
  · exact n2203_0_0j7
  · exact n2203_0_0j8
  · exact n2203_0_0j9
  · exact n2203_0_0j10
private theorem n2204_0_0j0 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t0
private theorem n2204_0_0j1 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t1
private theorem n2204_0_0j2 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t2
private theorem n2204_0_0j3 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t3
private theorem n2204_0_0j5 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t5
private theorem n2204_0_0j6 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2204_0_0v (fun _ => activeSpan123) n2204_0_0t6
private theorem n2204_0_0j7 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t7
private theorem n2204_0_0j8 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t8
private theorem n2204_0_0j9 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2204_0_0v (by simp) n2204_0_0t9
private theorem n2204_0_0j4 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2204_valid endpointValue2205_valid endpointPass2204_4
private theorem n2204_0_0j10 : SpanFeatureComponent (atomOwner ⟨2204,by decide⟩) 123 (⟨54625537,88473600,by decide,by decide⟩ : ℚ) (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2204_valid endpointValue2205_valid endpointPass2204_10
theorem atomReplay2204 : Numerics.SpanFeatureBounds (atomOwner ⟨2204,by decide⟩) (atomSpan ⟨2204,by decide⟩) (atomLeft ⟨2204,by decide⟩) (atomRight ⟨2204,by decide⟩) := by
  have hs : atomSpan ⟨2204,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2204,by decide⟩ = (⟨54625537,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2204,by decide⟩ = (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2204_0_0j0
  · exact n2204_0_0j1
  · exact n2204_0_0j2
  · exact n2204_0_0j3
  · exact n2204_0_0j4
  · exact n2204_0_0j5
  · exact n2204_0_0j6
  · exact n2204_0_0j7
  · exact n2204_0_0j8
  · exact n2204_0_0j9
  · exact n2204_0_0j10
private theorem n2205_0_0j0 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t0
private theorem n2205_0_0j1 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t1
private theorem n2205_0_0j2 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t2
private theorem n2205_0_0j3 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t3
private theorem n2205_0_0j5 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t5
private theorem n2205_0_0j6 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2205_0_0v (fun _ => activeSpan123) n2205_0_0t6
private theorem n2205_0_0j7 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t7
private theorem n2205_0_0j8 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t8
private theorem n2205_0_0j9 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2205_0_0v (by simp) n2205_0_0t9
private theorem n2205_0_0j4 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2205_valid endpointValue2206_valid endpointPass2205_4
private theorem n2205_0_0j10 : SpanFeatureComponent (atomOwner ⟨2205,by decide⟩) 123 (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) (⟨129486849,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2205_valid endpointValue2206_valid endpointPass2205_10
theorem atomReplay2205 : Numerics.SpanFeatureBounds (atomOwner ⟨2205,by decide⟩) (atomSpan ⟨2205,by decide⟩) (atomLeft ⟨2205,by decide⟩) (atomRight ⟨2205,by decide⟩) := by
  have hs : atomSpan ⟨2205,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2205,by decide⟩ = (⟨27968717143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2205,by decide⟩ = (⟨129486849,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2205_0_0j0
  · exact n2205_0_0j1
  · exact n2205_0_0j2
  · exact n2205_0_0j3
  · exact n2205_0_0j4
  · exact n2205_0_0j5
  · exact n2205_0_0j6
  · exact n2205_0_0j7
  · exact n2205_0_0j8
  · exact n2205_0_0j9
  · exact n2205_0_0j10
private theorem n2206_0_0j0 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t0
private theorem n2206_0_0j1 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t1
private theorem n2206_0_0j2 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t2
private theorem n2206_0_0j3 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t3
private theorem n2206_0_0j5 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t5
private theorem n2206_0_0j6 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2206_0_0v (fun _ => activeSpan123) n2206_0_0t6
private theorem n2206_0_0j7 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t7
private theorem n2206_0_0j8 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t8
private theorem n2206_0_0j9 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2206_0_0v (by simp) n2206_0_0t9
private theorem n2206_0_0j4 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2206_valid endpointValue2207_valid endpointPass2206_4
private theorem n2206_0_0j10 : SpanFeatureComponent (atomOwner ⟨2206,by decide⟩) 123 (⟨129486849,209715200,by decide,by decide⟩ : ℚ) (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2206_valid endpointValue2207_valid endpointPass2206_10
theorem atomReplay2206 : Numerics.SpanFeatureBounds (atomOwner ⟨2206,by decide⟩) (atomSpan ⟨2206,by decide⟩) (atomLeft ⟨2206,by decide⟩) (atomRight ⟨2206,by decide⟩) := by
  have hs : atomSpan ⟨2206,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2206,by decide⟩ = (⟨129486849,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2206,by decide⟩ = (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2206_0_0j0
  · exact n2206_0_0j1
  · exact n2206_0_0j2
  · exact n2206_0_0j3
  · exact n2206_0_0j4
  · exact n2206_0_0j5
  · exact n2206_0_0j6
  · exact n2206_0_0j7
  · exact n2206_0_0j8
  · exact n2206_0_0j9
  · exact n2206_0_0j10
private theorem n2207_0_0j0 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t0
private theorem n2207_0_0j1 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t1
private theorem n2207_0_0j2 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t2
private theorem n2207_0_0j3 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t3
private theorem n2207_0_0j5 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t5
private theorem n2207_0_0j6 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2207_0_0v (fun _ => activeSpan123) n2207_0_0t6
private theorem n2207_0_0j7 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t7
private theorem n2207_0_0j8 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t8
private theorem n2207_0_0j9 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2207_0_0v (by simp) n2207_0_0t9
private theorem n2207_0_0j4 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2207_valid endpointValue2208_valid endpointPass2207_4
private theorem n2207_0_0j10 : SpanFeatureComponent (atomOwner ⟨2207,by decide⟩) 123 (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) (⟨437031937,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2207_valid endpointValue2208_valid endpointPass2207_10
theorem atomReplay2207 : Numerics.SpanFeatureBounds (atomOwner ⟨2207,by decide⟩) (atomSpan ⟨2207,by decide⟩) (atomLeft ⟨2207,by decide⟩) (atomRight ⟨2207,by decide⟩) := by
  have hs : atomSpan ⟨2207,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2207,by decide⟩ = (⟨27969601661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2207,by decide⟩ = (⟨437031937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2207_0_0j0
  · exact n2207_0_0j1
  · exact n2207_0_0j2
  · exact n2207_0_0j3
  · exact n2207_0_0j4
  · exact n2207_0_0j5
  · exact n2207_0_0j6
  · exact n2207_0_0j7
  · exact n2207_0_0j8
  · exact n2207_0_0j9
  · exact n2207_0_0j10

theorem replayPart68 : CoversIndices AtomReplayed 2176 2208 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2176 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2176
  · intro h
    exact atomReplay2177
  · intro h
    exact atomReplay2178
  · intro h
    exact atomReplay2179
  · intro h
    exact atomReplay2180
  · intro h
    exact atomReplay2181
  · intro h
    exact atomReplay2182
  · intro h
    exact atomReplay2183
  · intro h
    exact atomReplay2184
  · intro h
    exact atomReplay2185
  · intro h
    exact atomReplay2186
  · intro h
    exact atomReplay2187
  · intro h
    exact atomReplay2188
  · intro h
    exact atomReplay2189
  · intro h
    exact atomReplay2190
  · intro h
    exact atomReplay2191
  · intro h
    exact atomReplay2192
  · intro h
    exact atomReplay2193
  · intro h
    exact atomReplay2194
  · intro h
    exact atomReplay2195
  · intro h
    exact atomReplay2196
  · intro h
    exact atomReplay2197
  · intro h
    exact atomReplay2198
  · intro h
    exact atomReplay2199
  · intro h
    exact atomReplay2200
  · intro h
    exact atomReplay2201
  · intro h
    exact atomReplay2202
  · intro h
    exact atomReplay2203
  · intro h
    exact atomReplay2204
  · intro h
    exact atomReplay2205
  · intro h
    exact atomReplay2206
  · intro h
    exact atomReplay2207
end Frankl.CertificateFeature
