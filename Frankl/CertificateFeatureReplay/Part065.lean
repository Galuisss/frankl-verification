import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part065
import Frankl.CertificateFeatureReplay.Part063
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2080_0_0j0 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t0
private theorem n2080_0_0j1 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t1
private theorem n2080_0_0j2 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t2
private theorem n2080_0_0j3 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t3
private theorem n2080_0_0j5 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t5
private theorem n2080_0_0j6 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2080_0_0v (fun _ => activeSpan123) n2080_0_0t6
private theorem n2080_0_0j7 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t7
private theorem n2080_0_0j8 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t8
private theorem n2080_0_0j9 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2080_0_0v (by simp) n2080_0_0t9
private theorem n2080_0_0j4 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2080_valid endpointValue2081_valid endpointPass2080_4
private theorem n2080_0_0j10 : SpanFeatureComponent (atomOwner ⟨2080,by decide⟩) 123 (⟨16154931,26214400,by decide,by decide⟩ : ℚ) (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2080_valid endpointValue2081_valid endpointPass2080_10
theorem atomReplay2080 : Numerics.SpanFeatureBounds (atomOwner ⟨2080,by decide⟩) (atomSpan ⟨2080,by decide⟩) (atomLeft ⟨2080,by decide⟩) (atomRight ⟨2080,by decide⟩) := by
  have hs : atomSpan ⟨2080,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2080,by decide⟩ = (⟨16154931,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2080,by decide⟩ = (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2080_0_0j0
  · exact n2080_0_0j1
  · exact n2080_0_0j2
  · exact n2080_0_0j3
  · exact n2080_0_0j4
  · exact n2080_0_0j5
  · exact n2080_0_0j6
  · exact n2080_0_0j7
  · exact n2080_0_0j8
  · exact n2080_0_0j9
  · exact n2080_0_0j10
private theorem n2081_0_0j0 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t0
private theorem n2081_0_0j1 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t1
private theorem n2081_0_0j2 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t2
private theorem n2081_0_0j3 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t3
private theorem n2081_0_0j5 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t5
private theorem n2081_0_0j6 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2081_0_0v (fun _ => activeSpan123) n2081_0_0t6
private theorem n2081_0_0j7 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t7
private theorem n2081_0_0j8 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t8
private theorem n2081_0_0j9 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2081_0_0v (by simp) n2081_0_0t9
private theorem n2081_0_0j4 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2081_valid endpointValue2082_valid endpointPass2081_4
private theorem n2081_0_0j10 : SpanFeatureComponent (atomOwner ⟨2081,by decide⟩) 123 (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2081_valid endpointValue2082_valid endpointPass2081_10
theorem atomReplay2081 : Numerics.SpanFeatureBounds (atomOwner ⟨2081,by decide⟩) (atomSpan ⟨2081,by decide⟩) (atomLeft ⟨2081,by decide⟩) (atomRight ⟨2081,by decide⟩) := by
  have hs : atomSpan ⟨2081,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2081,by decide⟩ = (⟨27916111259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2081,by decide⟩ = (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2081_0_0j0
  · exact n2081_0_0j1
  · exact n2081_0_0j2
  · exact n2081_0_0j3
  · exact n2081_0_0j4
  · exact n2081_0_0j5
  · exact n2081_0_0j6
  · exact n2081_0_0j7
  · exact n2081_0_0j8
  · exact n2081_0_0j9
  · exact n2081_0_0j10
private theorem n2082_0_0j0 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t0
private theorem n2082_0_0j1 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t1
private theorem n2082_0_0j2 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t2
private theorem n2082_0_0j3 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t3
private theorem n2082_0_0j5 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t5
private theorem n2082_0_0j6 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2082_0_0v (fun _ => activeSpan123) n2082_0_0t6
private theorem n2082_0_0j7 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t7
private theorem n2082_0_0j8 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t8
private theorem n2082_0_0j9 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2082_0_0v (by simp) n2082_0_0t9
private theorem n2082_0_0j4 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2082_valid endpointValue2083_valid endpointPass2082_4
private theorem n2082_0_0j10 : SpanFeatureComponent (atomOwner ⟨2082,by decide⟩) 123 (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2082_valid endpointValue2083_valid endpointPass2082_10
theorem atomReplay2082 : Numerics.SpanFeatureBounds (atomOwner ⟨2082,by decide⟩) (atomSpan ⟨2082,by decide⟩) (atomLeft ⟨2082,by decide⟩) (atomRight ⟨2082,by decide⟩) := by
  have hs : atomSpan ⟨2082,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2082,by decide⟩ = (⟨3489562817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2082,by decide⟩ = (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2082_0_0j0
  · exact n2082_0_0j1
  · exact n2082_0_0j2
  · exact n2082_0_0j3
  · exact n2082_0_0j4
  · exact n2082_0_0j5
  · exact n2082_0_0j6
  · exact n2082_0_0j7
  · exact n2082_0_0j8
  · exact n2082_0_0j9
  · exact n2082_0_0j10
private theorem n2083_0_0j0 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t0
private theorem n2083_0_0j1 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t1
private theorem n2083_0_0j2 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t2
private theorem n2083_0_0j3 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t3
private theorem n2083_0_0j5 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t5
private theorem n2083_0_0j6 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2083_0_0v (fun _ => activeSpan123) n2083_0_0t6
private theorem n2083_0_0j7 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t7
private theorem n2083_0_0j8 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t8
private theorem n2083_0_0j9 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2083_0_0v (by simp) n2083_0_0t9
private theorem n2083_0_0j4 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2083_valid endpointValue2084_valid endpointPass2083_4
private theorem n2083_0_0j10 : SpanFeatureComponent (atomOwner ⟨2083,by decide⟩) 123 (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) (⟨416,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2083_valid endpointValue2084_valid endpointPass2083_10
theorem atomReplay2083 : Numerics.SpanFeatureBounds (atomOwner ⟨2083,by decide⟩) (atomSpan ⟨2083,by decide⟩) (atomLeft ⟨2083,by decide⟩) (atomRight ⟨2083,by decide⟩) := by
  have hs : atomSpan ⟨2083,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2083,by decide⟩ = (⟨1033959059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2083,by decide⟩ = (⟨416,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2083_0_0j0
  · exact n2083_0_0j1
  · exact n2083_0_0j2
  · exact n2083_0_0j3
  · exact n2083_0_0j4
  · exact n2083_0_0j5
  · exact n2083_0_0j6
  · exact n2083_0_0j7
  · exact n2083_0_0j8
  · exact n2083_0_0j9
  · exact n2083_0_0j10
private theorem n2084_0_0j0 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t0
private theorem n2084_0_0j1 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t1
private theorem n2084_0_0j2 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t2
private theorem n2084_0_0j3 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t3
private theorem n2084_0_0j5 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t5
private theorem n2084_0_0j6 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2084_0_0v (fun _ => activeSpan123) n2084_0_0t6
private theorem n2084_0_0j7 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t7
private theorem n2084_0_0j8 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t8
private theorem n2084_0_0j9 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2084_0_0v (by simp) n2084_0_0t9
private theorem n2084_0_0j4 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2084_valid endpointValue2085_valid endpointPass2084_4
private theorem n2084_0_0j10 : SpanFeatureComponent (atomOwner ⟨2084,by decide⟩) 123 (⟨416,675,by decide,by decide⟩ : ℚ) (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2084_valid endpointValue2085_valid endpointPass2084_10
theorem atomReplay2084 : Numerics.SpanFeatureBounds (atomOwner ⟨2084,by decide⟩) (atomSpan ⟨2084,by decide⟩) (atomLeft ⟨2084,by decide⟩) (atomRight ⟨2084,by decide⟩) := by
  have hs : atomSpan ⟨2084,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2084,by decide⟩ = (⟨416,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2084,by decide⟩ = (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2084_0_0j0
  · exact n2084_0_0j1
  · exact n2084_0_0j2
  · exact n2084_0_0j3
  · exact n2084_0_0j4
  · exact n2084_0_0j5
  · exact n2084_0_0j6
  · exact n2084_0_0j7
  · exact n2084_0_0j8
  · exact n2084_0_0j9
  · exact n2084_0_0j10
private theorem n2085_0_0j0 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t0
private theorem n2085_0_0j1 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t1
private theorem n2085_0_0j2 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t2
private theorem n2085_0_0j3 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t3
private theorem n2085_0_0j5 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t5
private theorem n2085_0_0j6 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2085_0_0v (fun _ => activeSpan123) n2085_0_0t6
private theorem n2085_0_0j7 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t7
private theorem n2085_0_0j8 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t8
private theorem n2085_0_0j9 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2085_0_0v (by simp) n2085_0_0t9
private theorem n2085_0_0j4 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2085_valid endpointValue2086_valid endpointPass2085_4
private theorem n2085_0_0j10 : SpanFeatureComponent (atomOwner ⟨2085,by decide⟩) 123 (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) (⟨129250349,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2085_valid endpointValue2086_valid endpointPass2085_10
theorem atomReplay2085 : Numerics.SpanFeatureBounds (atomOwner ⟨2085,by decide⟩) (atomSpan ⟨2085,by decide⟩) (atomLeft ⟨2085,by decide⟩) (atomRight ⟨2085,by decide⟩) := by
  have hs : atomSpan ⟨2085,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2085,by decide⟩ = (⟨27917681023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2085,by decide⟩ = (⟨129250349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2085_0_0j0
  · exact n2085_0_0j1
  · exact n2085_0_0j2
  · exact n2085_0_0j3
  · exact n2085_0_0j4
  · exact n2085_0_0j5
  · exact n2085_0_0j6
  · exact n2085_0_0j7
  · exact n2085_0_0j8
  · exact n2085_0_0j9
  · exact n2085_0_0j10
private theorem n2086_0_0j0 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t0
private theorem n2086_0_0j1 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t1
private theorem n2086_0_0j2 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t2
private theorem n2086_0_0j3 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t3
private theorem n2086_0_0j5 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t5
private theorem n2086_0_0j6 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2086_0_0v (fun _ => activeSpan123) n2086_0_0t6
private theorem n2086_0_0j7 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t7
private theorem n2086_0_0j8 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t8
private theorem n2086_0_0j9 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2086_0_0v (by simp) n2086_0_0t9
private theorem n2086_0_0j4 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2086_valid endpointValue2087_valid endpointPass2086_4
private theorem n2086_0_0j10 : SpanFeatureComponent (atomOwner ⟨2086,by decide⟩) 123 (⟨129250349,209715200,by decide,by decide⟩ : ℚ) (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2086_valid endpointValue2087_valid endpointPass2086_10
theorem atomReplay2086 : Numerics.SpanFeatureBounds (atomOwner ⟨2086,by decide⟩) (atomSpan ⟨2086,by decide⟩) (atomLeft ⟨2086,by decide⟩) (atomRight ⟨2086,by decide⟩) := by
  have hs : atomSpan ⟨2086,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2086,by decide⟩ = (⟨129250349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2086,by decide⟩ = (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2086_0_0j0
  · exact n2086_0_0j1
  · exact n2086_0_0j2
  · exact n2086_0_0j3
  · exact n2086_0_0j4
  · exact n2086_0_0j5
  · exact n2086_0_0j6
  · exact n2086_0_0j7
  · exact n2086_0_0j8
  · exact n2086_0_0j9
  · exact n2086_0_0j10
private theorem n2087_0_0j0 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t0
private theorem n2087_0_0j1 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t1
private theorem n2087_0_0j2 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t2
private theorem n2087_0_0j3 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t3
private theorem n2087_0_0j5 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t5
private theorem n2087_0_0j6 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2087_0_0v (fun _ => activeSpan123) n2087_0_0t6
private theorem n2087_0_0j7 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t7
private theorem n2087_0_0j8 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t8
private theorem n2087_0_0j9 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2087_0_0v (by simp) n2087_0_0t9
private theorem n2087_0_0j4 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2087_valid endpointValue2088_valid endpointPass2087_4
private theorem n2087_0_0j10 : SpanFeatureComponent (atomOwner ⟨2087,by decide⟩) 123 (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) (⟨436232287,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2087_valid endpointValue2088_valid endpointPass2087_10
theorem atomReplay2087 : Numerics.SpanFeatureBounds (atomOwner ⟨2087,by decide⟩) (atomSpan ⟨2087,by decide⟩) (atomLeft ⟨2087,by decide⟩) (atomRight ⟨2087,by decide⟩) := by
  have hs : atomSpan ⟨2087,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2087,by decide⟩ = (⟨27918470501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2087,by decide⟩ = (⟨436232287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2087_0_0j0
  · exact n2087_0_0j1
  · exact n2087_0_0j2
  · exact n2087_0_0j3
  · exact n2087_0_0j4
  · exact n2087_0_0j5
  · exact n2087_0_0j6
  · exact n2087_0_0j7
  · exact n2087_0_0j8
  · exact n2087_0_0j9
  · exact n2087_0_0j10
private theorem n2088_0_0j0 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t0
private theorem n2088_0_0j1 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t1
private theorem n2088_0_0j2 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t2
private theorem n2088_0_0j3 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t3
private theorem n2088_0_0j5 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t5
private theorem n2088_0_0j6 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2088_0_0v (fun _ => activeSpan123) n2088_0_0t6
private theorem n2088_0_0j7 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t7
private theorem n2088_0_0j8 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t8
private theorem n2088_0_0j9 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2088_0_0v (by simp) n2088_0_0t9
private theorem n2088_0_0j4 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2088_valid endpointValue2089_valid endpointPass2088_4
private theorem n2088_0_0j10 : SpanFeatureComponent (atomOwner ⟨2088,by decide⟩) 123 (⟨436232287,707788800,by decide,by decide⟩ : ℚ) (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2088_valid endpointValue2089_valid endpointPass2088_10
theorem atomReplay2088 : Numerics.SpanFeatureBounds (atomOwner ⟨2088,by decide⟩) (atomSpan ⟨2088,by decide⟩) (atomLeft ⟨2088,by decide⟩) (atomRight ⟨2088,by decide⟩) := by
  have hs : atomSpan ⟨2088,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2088,by decide⟩ = (⟨436232287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2088,by decide⟩ = (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2088_0_0j0
  · exact n2088_0_0j1
  · exact n2088_0_0j2
  · exact n2088_0_0j3
  · exact n2088_0_0j4
  · exact n2088_0_0j5
  · exact n2088_0_0j6
  · exact n2088_0_0j7
  · exact n2088_0_0j8
  · exact n2088_0_0j9
  · exact n2088_0_0j10
private theorem n2089_0_0j0 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t0
private theorem n2089_0_0j1 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t1
private theorem n2089_0_0j2 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t2
private theorem n2089_0_0j3 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t3
private theorem n2089_0_0j5 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t5
private theorem n2089_0_0j6 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2089_0_0v (fun _ => activeSpan123) n2089_0_0t6
private theorem n2089_0_0j7 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t7
private theorem n2089_0_0j8 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t8
private theorem n2089_0_0j9 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2089_0_0v (by simp) n2089_0_0t9
private theorem n2089_0_0j4 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2089_valid endpointValue2090_valid endpointPass2089_4
private theorem n2089_0_0j10 : SpanFeatureComponent (atomOwner ⟨2089,by decide⟩) 123 (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2089_valid endpointValue2090_valid endpointPass2089_10
theorem atomReplay2089 : Numerics.SpanFeatureBounds (atomOwner ⟨2089,by decide⟩) (atomSpan ⟨2089,by decide⟩) (atomLeft ⟨2089,by decide⟩) (atomRight ⟨2089,by decide⟩) := by
  have hs : atomSpan ⟨2089,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2089,by decide⟩ = (⟨1034046777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2089,by decide⟩ = (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2089_0_0j0
  · exact n2089_0_0j1
  · exact n2089_0_0j2
  · exact n2089_0_0j3
  · exact n2089_0_0j4
  · exact n2089_0_0j5
  · exact n2089_0_0j6
  · exact n2089_0_0j7
  · exact n2089_0_0j8
  · exact n2089_0_0j9
  · exact n2089_0_0j10
private theorem n2090_0_0j0 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t0
private theorem n2090_0_0j1 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t1
private theorem n2090_0_0j2 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t2
private theorem n2090_0_0j3 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t3
private theorem n2090_0_0j5 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t5
private theorem n2090_0_0j6 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2090_0_0v (fun _ => activeSpan123) n2090_0_0t6
private theorem n2090_0_0j7 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t7
private theorem n2090_0_0j8 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t8
private theorem n2090_0_0j9 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2090_0_0v (by simp) n2090_0_0t9
private theorem n2090_0_0j4 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2090_valid endpointValue2091_valid endpointPass2090_4
private theorem n2090_0_0j10 : SpanFeatureComponent (atomOwner ⟨2090,by decide⟩) 123 (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2090_valid endpointValue2091_valid endpointPass2090_10
theorem atomReplay2090 : Numerics.SpanFeatureBounds (atomOwner ⟨2090,by decide⟩) (atomSpan ⟨2090,by decide⟩) (atomLeft ⟨2090,by decide⟩) (atomRight ⟨2090,by decide⟩) := by
  have hs : atomSpan ⟨2090,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2090,by decide⟩ = (⟨3489957541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2090,by decide⟩ = (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2090_0_0j0
  · exact n2090_0_0j1
  · exact n2090_0_0j2
  · exact n2090_0_0j3
  · exact n2090_0_0j4
  · exact n2090_0_0j5
  · exact n2090_0_0j6
  · exact n2090_0_0j7
  · exact n2090_0_0j8
  · exact n2090_0_0j9
  · exact n2090_0_0j10
private theorem n2091_0_0j0 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t0
private theorem n2091_0_0j1 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t1
private theorem n2091_0_0j2 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t2
private theorem n2091_0_0j3 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t3
private theorem n2091_0_0j5 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t5
private theorem n2091_0_0j6 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2091_0_0v (fun _ => activeSpan123) n2091_0_0t6
private theorem n2091_0_0j7 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t7
private theorem n2091_0_0j8 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t8
private theorem n2091_0_0j9 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2091_0_0v (by simp) n2091_0_0t9
private theorem n2091_0_0j4 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2091_valid endpointValue2092_valid endpointPass2091_4
private theorem n2091_0_0j10 : SpanFeatureComponent (atomOwner ⟨2091,by decide⟩) 123 (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) (⟨2019709,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2091_valid endpointValue2092_valid endpointPass2091_10
theorem atomReplay2091 : Numerics.SpanFeatureBounds (atomOwner ⟨2091,by decide⟩) (atomSpan ⟨2091,by decide⟩) (atomLeft ⟨2091,by decide⟩) (atomRight ⟨2091,by decide⟩) := by
  have hs : atomSpan ⟨2091,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2091,by decide⟩ = (⟨27920058409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2091,by decide⟩ = (⟨2019709,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2091_0_0j0
  · exact n2091_0_0j1
  · exact n2091_0_0j2
  · exact n2091_0_0j3
  · exact n2091_0_0j4
  · exact n2091_0_0j5
  · exact n2091_0_0j6
  · exact n2091_0_0j7
  · exact n2091_0_0j8
  · exact n2091_0_0j9
  · exact n2091_0_0j10
private theorem n2092_0_0j0 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t0
private theorem n2092_0_0j1 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t1
private theorem n2092_0_0j2 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t2
private theorem n2092_0_0j3 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t3
private theorem n2092_0_0j5 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t5
private theorem n2092_0_0j6 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2092_0_0v (fun _ => activeSpan123) n2092_0_0t6
private theorem n2092_0_0j7 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t7
private theorem n2092_0_0j8 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t8
private theorem n2092_0_0j9 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2092_0_0v (by simp) n2092_0_0t9
private theorem n2092_0_0j4 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2092_valid endpointValue2093_valid endpointPass2092_4
private theorem n2092_0_0j10 : SpanFeatureComponent (atomOwner ⟨2092,by decide⟩) 123 (⟨2019709,3276800,by decide,by decide⟩ : ℚ) (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2092_valid endpointValue2093_valid endpointPass2092_10
theorem atomReplay2092 : Numerics.SpanFeatureBounds (atomOwner ⟨2092,by decide⟩) (atomSpan ⟨2092,by decide⟩) (atomLeft ⟨2092,by decide⟩) (atomRight ⟨2092,by decide⟩) := by
  have hs : atomSpan ⟨2092,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2092,by decide⟩ = (⟨2019709,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2092,by decide⟩ = (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2092_0_0j0
  · exact n2092_0_0j1
  · exact n2092_0_0j2
  · exact n2092_0_0j3
  · exact n2092_0_0j4
  · exact n2092_0_0j5
  · exact n2092_0_0j6
  · exact n2092_0_0j7
  · exact n2092_0_0j8
  · exact n2092_0_0j9
  · exact n2092_0_0j10
private theorem n2093_0_0j0 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t0
private theorem n2093_0_0j1 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t1
private theorem n2093_0_0j2 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t2
private theorem n2093_0_0j3 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t3
private theorem n2093_0_0j5 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t5
private theorem n2093_0_0j6 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2093_0_0v (fun _ => activeSpan123) n2093_0_0t6
private theorem n2093_0_0j7 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t7
private theorem n2093_0_0j8 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t8
private theorem n2093_0_0j9 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2093_0_0v (by simp) n2093_0_0t9
private theorem n2093_0_0j4 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2093_valid endpointValue2094_valid endpointPass2093_4
private theorem n2093_0_0j10 : SpanFeatureComponent (atomOwner ⟨2093,by decide⟩) 123 (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2093_valid endpointValue2094_valid endpointPass2093_10
theorem atomReplay2093 : Numerics.SpanFeatureBounds (atomOwner ⟨2093,by decide⟩) (atomSpan ⟨2093,by decide⟩) (atomLeft ⟨2093,by decide⟩) (atomRight ⟨2093,by decide⟩) := by
  have hs : atomSpan ⟨2093,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2093,by decide⟩ = (⟨27920856743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2093,by decide⟩ = (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2093_0_0j0
  · exact n2093_0_0j1
  · exact n2093_0_0j2
  · exact n2093_0_0j3
  · exact n2093_0_0j4
  · exact n2093_0_0j5
  · exact n2093_0_0j6
  · exact n2093_0_0j7
  · exact n2093_0_0j8
  · exact n2093_0_0j9
  · exact n2093_0_0j10
private theorem n2094_0_0j0 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t0
private theorem n2094_0_0j1 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t1
private theorem n2094_0_0j2 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t2
private theorem n2094_0_0j3 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t3
private theorem n2094_0_0j5 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t5
private theorem n2094_0_0j6 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2094_0_0v (fun _ => activeSpan123) n2094_0_0t6
private theorem n2094_0_0j7 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t7
private theorem n2094_0_0j8 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t8
private theorem n2094_0_0j9 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2094_0_0v (by simp) n2094_0_0t9
private theorem n2094_0_0j4 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2094_valid endpointValue2095_valid endpointPass2094_4
private theorem n2094_0_0j10 : SpanFeatureComponent (atomOwner ⟨2094,by decide⟩) 123 (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2094_valid endpointValue2095_valid endpointPass2094_10
theorem atomReplay2094 : Numerics.SpanFeatureBounds (atomOwner ⟨2094,by decide⟩) (atomSpan ⟨2094,by decide⟩) (atomLeft ⟨2094,by decide⟩) (atomRight ⟨2094,by decide⟩) := by
  have hs : atomSpan ⟨2094,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2094,by decide⟩ = (⟨3490157123,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2094,by decide⟩ = (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2094_0_0j0
  · exact n2094_0_0j1
  · exact n2094_0_0j2
  · exact n2094_0_0j3
  · exact n2094_0_0j4
  · exact n2094_0_0j5
  · exact n2094_0_0j6
  · exact n2094_0_0j7
  · exact n2094_0_0j8
  · exact n2094_0_0j9
  · exact n2094_0_0j10
private theorem n2095_0_0j0 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t0
private theorem n2095_0_0j1 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t1
private theorem n2095_0_0j2 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t2
private theorem n2095_0_0j3 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t3
private theorem n2095_0_0j5 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t5
private theorem n2095_0_0j6 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2095_0_0v (fun _ => activeSpan123) n2095_0_0t6
private theorem n2095_0_0j7 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t7
private theorem n2095_0_0j8 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t8
private theorem n2095_0_0j9 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2095_0_0v (by simp) n2095_0_0t9
private theorem n2095_0_0j4 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2095_valid endpointValue2096_valid endpointPass2095_4
private theorem n2095_0_0j10 : SpanFeatureComponent (atomOwner ⟨2095,by decide⟩) 123 (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) (⟨436282181,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2095_valid endpointValue2096_valid endpointPass2095_10
theorem atomReplay2095 : Numerics.SpanFeatureBounds (atomOwner ⟨2095,by decide⟩) (atomSpan ⟨2095,by decide⟩) (atomLeft ⟨2095,by decide⟩) (atomRight ⟨2095,by decide⟩) := by
  have hs : atomSpan ⟨2095,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2095,by decide⟩ = (⟨1034135479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2095,by decide⟩ = (⟨436282181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2095_0_0j0
  · exact n2095_0_0j1
  · exact n2095_0_0j2
  · exact n2095_0_0j3
  · exact n2095_0_0j4
  · exact n2095_0_0j5
  · exact n2095_0_0j6
  · exact n2095_0_0j7
  · exact n2095_0_0j8
  · exact n2095_0_0j9
  · exact n2095_0_0j10
private theorem n2096_0_0j0 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t0
private theorem n2096_0_0j1 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t1
private theorem n2096_0_0j2 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t2
private theorem n2096_0_0j3 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t3
private theorem n2096_0_0j5 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t5
private theorem n2096_0_0j6 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2096_0_0v (fun _ => activeSpan123) n2096_0_0t6
private theorem n2096_0_0j7 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t7
private theorem n2096_0_0j8 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t8
private theorem n2096_0_0j9 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2096_0_0v (by simp) n2096_0_0t9
private theorem n2096_0_0j4 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2096_valid endpointValue2097_valid endpointPass2096_4
private theorem n2096_0_0j10 : SpanFeatureComponent (atomOwner ⟨2096,by decide⟩) 123 (⟨436282181,707788800,by decide,by decide⟩ : ℚ) (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2096_valid endpointValue2097_valid endpointPass2096_10
theorem atomReplay2096 : Numerics.SpanFeatureBounds (atomOwner ⟨2096,by decide⟩) (atomSpan ⟨2096,by decide⟩) (atomLeft ⟨2096,by decide⟩) (atomRight ⟨2096,by decide⟩) := by
  have hs : atomSpan ⟨2096,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2096,by decide⟩ = (⟨436282181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2096,by decide⟩ = (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2096_0_0j0
  · exact n2096_0_0j1
  · exact n2096_0_0j2
  · exact n2096_0_0j3
  · exact n2096_0_0j4
  · exact n2096_0_0j5
  · exact n2096_0_0j6
  · exact n2096_0_0j7
  · exact n2096_0_0j8
  · exact n2096_0_0j9
  · exact n2096_0_0j10
private theorem n2097_0_0j0 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t0
private theorem n2097_0_0j1 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t1
private theorem n2097_0_0j2 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t2
private theorem n2097_0_0j3 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t3
private theorem n2097_0_0j5 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t5
private theorem n2097_0_0j6 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2097_0_0v (fun _ => activeSpan123) n2097_0_0t6
private theorem n2097_0_0j7 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t7
private theorem n2097_0_0j8 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t8
private theorem n2097_0_0j9 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2097_0_0v (by simp) n2097_0_0t9
private theorem n2097_0_0j4 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2097_valid endpointValue2098_valid endpointPass2097_4
private theorem n2097_0_0j10 : SpanFeatureComponent (atomOwner ⟨2097,by decide⟩) 123 (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) (⟨129272523,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2097_valid endpointValue2098_valid endpointPass2097_10
theorem atomReplay2097 : Numerics.SpanFeatureBounds (atomOwner ⟨2097,by decide⟩) (atomSpan ⟨2097,by decide⟩) (atomLeft ⟨2097,by decide⟩) (atomRight ⟨2097,by decide⟩) := by
  have hs : atomSpan ⟨2097,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2097,by decide⟩ = (⟨27922461931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2097,by decide⟩ = (⟨129272523,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2097_0_0j0
  · exact n2097_0_0j1
  · exact n2097_0_0j2
  · exact n2097_0_0j3
  · exact n2097_0_0j4
  · exact n2097_0_0j5
  · exact n2097_0_0j6
  · exact n2097_0_0j7
  · exact n2097_0_0j8
  · exact n2097_0_0j9
  · exact n2097_0_0j10
private theorem n2098_0_0j0 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t0
private theorem n2098_0_0j1 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t1
private theorem n2098_0_0j2 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t2
private theorem n2098_0_0j3 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t3
private theorem n2098_0_0j5 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t5
private theorem n2098_0_0j6 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2098_0_0v (fun _ => activeSpan123) n2098_0_0t6
private theorem n2098_0_0j7 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t7
private theorem n2098_0_0j8 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t8
private theorem n2098_0_0j9 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2098_0_0v (by simp) n2098_0_0t9
private theorem n2098_0_0j4 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2098_valid endpointValue2099_valid endpointPass2098_4
private theorem n2098_0_0j10 : SpanFeatureComponent (atomOwner ⟨2098,by decide⟩) 123 (⟨129272523,209715200,by decide,by decide⟩ : ℚ) (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2098_valid endpointValue2099_valid endpointPass2098_10
theorem atomReplay2098 : Numerics.SpanFeatureBounds (atomOwner ⟨2098,by decide⟩) (atomSpan ⟨2098,by decide⟩) (atomLeft ⟨2098,by decide⟩) (atomRight ⟨2098,by decide⟩) := by
  have hs : atomSpan ⟨2098,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2098,by decide⟩ = (⟨129272523,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2098,by decide⟩ = (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2098_0_0j0
  · exact n2098_0_0j1
  · exact n2098_0_0j2
  · exact n2098_0_0j3
  · exact n2098_0_0j4
  · exact n2098_0_0j5
  · exact n2098_0_0j6
  · exact n2098_0_0j7
  · exact n2098_0_0j8
  · exact n2098_0_0j9
  · exact n2098_0_0j10
private theorem n2099_0_0j0 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t0
private theorem n2099_0_0j1 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t1
private theorem n2099_0_0j2 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t2
private theorem n2099_0_0j3 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t3
private theorem n2099_0_0j5 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t5
private theorem n2099_0_0j6 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2099_0_0v (fun _ => activeSpan123) n2099_0_0t6
private theorem n2099_0_0j7 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t7
private theorem n2099_0_0j8 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t8
private theorem n2099_0_0j9 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2099_0_0v (by simp) n2099_0_0t9
private theorem n2099_0_0j4 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2099_valid endpointValue2100_valid endpointPass2099_4
private theorem n2099_0_0j10 : SpanFeatureComponent (atomOwner ⟨2099,by decide⟩) 123 (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) (⟨6817303,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2099_valid endpointValue2100_valid endpointPass2099_10
theorem atomReplay2099 : Numerics.SpanFeatureBounds (atomOwner ⟨2099,by decide⟩) (atomSpan ⟨2099,by decide⟩) (atomLeft ⟨2099,by decide⟩) (atomRight ⟨2099,by decide⟩) := by
  have hs : atomSpan ⟨2099,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2099,by decide⟩ = (⟨27923268689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2099,by decide⟩ = (⟨6817303,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2099_0_0j0
  · exact n2099_0_0j1
  · exact n2099_0_0j2
  · exact n2099_0_0j3
  · exact n2099_0_0j4
  · exact n2099_0_0j5
  · exact n2099_0_0j6
  · exact n2099_0_0j7
  · exact n2099_0_0j8
  · exact n2099_0_0j9
  · exact n2099_0_0j10
private theorem n2100_0_0j0 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t0
private theorem n2100_0_0j1 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t1
private theorem n2100_0_0j2 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t2
private theorem n2100_0_0j3 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t3
private theorem n2100_0_0j5 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t5
private theorem n2100_0_0j6 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2100_0_0v (fun _ => activeSpan123) n2100_0_0t6
private theorem n2100_0_0j7 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t7
private theorem n2100_0_0j8 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t8
private theorem n2100_0_0j9 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2100_0_0v (by simp) n2100_0_0t9
private theorem n2100_0_0j4 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2100_valid endpointValue2101_valid endpointPass2100_4
private theorem n2100_0_0j10 : SpanFeatureComponent (atomOwner ⟨2100,by decide⟩) 123 (⟨6817303,11059200,by decide,by decide⟩ : ℚ) (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2100_valid endpointValue2101_valid endpointPass2100_10
theorem atomReplay2100 : Numerics.SpanFeatureBounds (atomOwner ⟨2100,by decide⟩) (atomSpan ⟨2100,by decide⟩) (atomLeft ⟨2100,by decide⟩) (atomRight ⟨2100,by decide⟩) := by
  have hs : atomSpan ⟨2100,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2100,by decide⟩ = (⟨6817303,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2100,by decide⟩ = (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2100_0_0j0
  · exact n2100_0_0j1
  · exact n2100_0_0j2
  · exact n2100_0_0j3
  · exact n2100_0_0j4
  · exact n2100_0_0j5
  · exact n2100_0_0j6
  · exact n2100_0_0j7
  · exact n2100_0_0j8
  · exact n2100_0_0j9
  · exact n2100_0_0j10
private theorem n2101_0_0j0 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t0
private theorem n2101_0_0j1 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t1
private theorem n2101_0_0j2 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t2
private theorem n2101_0_0j3 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t3
private theorem n2101_0_0j5 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t5
private theorem n2101_0_0j6 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2101_0_0v (fun _ => activeSpan123) n2101_0_0t6
private theorem n2101_0_0j7 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t7
private theorem n2101_0_0j8 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t8
private theorem n2101_0_0j9 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2101_0_0v (by simp) n2101_0_0t9
private theorem n2101_0_0j4 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2101_valid endpointValue2102_valid endpointPass2101_4
private theorem n2101_0_0j10 : SpanFeatureComponent (atomOwner ⟨2101,by decide⟩) 123 (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2101_valid endpointValue2102_valid endpointPass2101_10
theorem atomReplay2101 : Numerics.SpanFeatureBounds (atomOwner ⟨2101,by decide⟩) (atomSpan ⟨2101,by decide⟩) (atomLeft ⟨2101,by decide⟩) (atomRight ⟨2101,by decide⟩) := by
  have hs : atomSpan ⟨2101,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2101,by decide⟩ = (⟨1034225117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2101,by decide⟩ = (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2101_0_0j0
  · exact n2101_0_0j1
  · exact n2101_0_0j2
  · exact n2101_0_0j3
  · exact n2101_0_0j4
  · exact n2101_0_0j5
  · exact n2101_0_0j6
  · exact n2101_0_0j7
  · exact n2101_0_0j8
  · exact n2101_0_0j9
  · exact n2101_0_0j10
private theorem n2102_0_0j0 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t0
private theorem n2102_0_0j1 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t1
private theorem n2102_0_0j2 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t2
private theorem n2102_0_0j3 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t3
private theorem n2102_0_0j5 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t5
private theorem n2102_0_0j6 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2102_0_0v (fun _ => activeSpan123) n2102_0_0t6
private theorem n2102_0_0j7 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t7
private theorem n2102_0_0j8 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t8
private theorem n2102_0_0j9 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2102_0_0v (by simp) n2102_0_0t9
private theorem n2102_0_0j4 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2102_valid endpointValue2103_valid endpointPass2102_4
private theorem n2102_0_0j10 : SpanFeatureComponent (atomOwner ⟨2102,by decide⟩) 123 (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2102_valid endpointValue2103_valid endpointPass2102_10
theorem atomReplay2102 : Numerics.SpanFeatureBounds (atomOwner ⟨2102,by decide⟩) (atomSpan ⟨2102,by decide⟩) (atomLeft ⟨2102,by decide⟩) (atomRight ⟨2102,by decide⟩) := by
  have hs : atomSpan ⟨2102,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2102,by decide⟩ = (⟨3490560487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2102,by decide⟩ = (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2102_0_0j0
  · exact n2102_0_0j1
  · exact n2102_0_0j2
  · exact n2102_0_0j3
  · exact n2102_0_0j4
  · exact n2102_0_0j5
  · exact n2102_0_0j6
  · exact n2102_0_0j7
  · exact n2102_0_0j8
  · exact n2102_0_0j9
  · exact n2102_0_0j10
private theorem n2103_0_0j0 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t0
private theorem n2103_0_0j1 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t1
private theorem n2103_0_0j2 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t2
private theorem n2103_0_0j3 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t3
private theorem n2103_0_0j5 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t5
private theorem n2103_0_0j6 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2103_0_0v (fun _ => activeSpan123) n2103_0_0t6
private theorem n2103_0_0j7 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t7
private theorem n2103_0_0j8 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t8
private theorem n2103_0_0j9 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2103_0_0v (by simp) n2103_0_0t9
private theorem n2103_0_0j4 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2103_valid endpointValue2104_valid endpointPass2103_4
private theorem n2103_0_0j10 : SpanFeatureComponent (atomOwner ⟨2103,by decide⟩) 123 (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) (⟨16160473,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2103_valid endpointValue2104_valid endpointPass2103_10
theorem atomReplay2103 : Numerics.SpanFeatureBounds (atomOwner ⟨2103,by decide⟩) (atomSpan ⟨2103,by decide⟩) (atomLeft ⟨2103,by decide⟩) (atomRight ⟨2103,by decide⟩) := by
  have hs : atomSpan ⟨2103,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2103,by decide⟩ = (⟨27924890293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2103,by decide⟩ = (⟨16160473,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2103_0_0j0
  · exact n2103_0_0j1
  · exact n2103_0_0j2
  · exact n2103_0_0j3
  · exact n2103_0_0j4
  · exact n2103_0_0j5
  · exact n2103_0_0j6
  · exact n2103_0_0j7
  · exact n2103_0_0j8
  · exact n2103_0_0j9
  · exact n2103_0_0j10
private theorem n2104_0_0j0 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t0
private theorem n2104_0_0j1 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t1
private theorem n2104_0_0j2 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t2
private theorem n2104_0_0j3 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t3
private theorem n2104_0_0j5 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t5
private theorem n2104_0_0j6 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2104_0_0v (fun _ => activeSpan123) n2104_0_0t6
private theorem n2104_0_0j7 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t7
private theorem n2104_0_0j8 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t8
private theorem n2104_0_0j9 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2104_0_0v (by simp) n2104_0_0t9
private theorem n2104_0_0j4 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2104_valid endpointValue2105_valid endpointPass2104_4
private theorem n2104_0_0j10 : SpanFeatureComponent (atomOwner ⟨2104,by decide⟩) 123 (⟨16160473,26214400,by decide,by decide⟩ : ℚ) (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2104_valid endpointValue2105_valid endpointPass2104_10
theorem atomReplay2104 : Numerics.SpanFeatureBounds (atomOwner ⟨2104,by decide⟩) (atomSpan ⟨2104,by decide⟩) (atomLeft ⟨2104,by decide⟩) (atomRight ⟨2104,by decide⟩) := by
  have hs : atomSpan ⟨2104,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2104,by decide⟩ = (⟨16160473,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2104,by decide⟩ = (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2104_0_0j0
  · exact n2104_0_0j1
  · exact n2104_0_0j2
  · exact n2104_0_0j3
  · exact n2104_0_0j4
  · exact n2104_0_0j5
  · exact n2104_0_0j6
  · exact n2104_0_0j7
  · exact n2104_0_0j8
  · exact n2104_0_0j9
  · exact n2104_0_0j10
private theorem n2105_0_0j0 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t0
private theorem n2105_0_0j1 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t1
private theorem n2105_0_0j2 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t2
private theorem n2105_0_0j3 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t3
private theorem n2105_0_0j5 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t5
private theorem n2105_0_0j6 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2105_0_0v (fun _ => activeSpan123) n2105_0_0t6
private theorem n2105_0_0j7 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t7
private theorem n2105_0_0j8 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t8
private theorem n2105_0_0j9 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2105_0_0v (by simp) n2105_0_0t9
private theorem n2105_0_0j4 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2105_valid endpointValue2106_valid endpointPass2105_4
private theorem n2105_0_0j10 : SpanFeatureComponent (atomOwner ⟨2105,by decide⟩) 123 (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2105_valid endpointValue2106_valid endpointPass2105_10
theorem atomReplay2105 : Numerics.SpanFeatureBounds (atomOwner ⟨2105,by decide⟩) (atomSpan ⟨2105,by decide⟩) (atomLeft ⟨2105,by decide⟩) (atomRight ⟨2105,by decide⟩) := by
  have hs : atomSpan ⟨2105,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2105,by decide⟩ = (⟨27925705043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2105,by decide⟩ = (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2105_0_0j0
  · exact n2105_0_0j1
  · exact n2105_0_0j2
  · exact n2105_0_0j3
  · exact n2105_0_0j4
  · exact n2105_0_0j5
  · exact n2105_0_0j6
  · exact n2105_0_0j7
  · exact n2105_0_0j8
  · exact n2105_0_0j9
  · exact n2105_0_0j10
private theorem n2106_0_0j0 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t0
private theorem n2106_0_0j1 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t1
private theorem n2106_0_0j2 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t2
private theorem n2106_0_0j3 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t3
private theorem n2106_0_0j5 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t5
private theorem n2106_0_0j6 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2106_0_0v (fun _ => activeSpan123) n2106_0_0t6
private theorem n2106_0_0j7 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t7
private theorem n2106_0_0j8 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t8
private theorem n2106_0_0j9 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2106_0_0v (by simp) n2106_0_0t9
private theorem n2106_0_0j4 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2106_valid endpointValue2107_valid endpointPass2106_4
private theorem n2106_0_0j10 : SpanFeatureComponent (atomOwner ⟨2106,by decide⟩) 123 (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2106_valid endpointValue2107_valid endpointPass2106_10
theorem atomReplay2106 : Numerics.SpanFeatureBounds (atomOwner ⟨2106,by decide⟩) (atomSpan ⟨2106,by decide⟩) (atomLeft ⟨2106,by decide⟩) (atomRight ⟨2106,by decide⟩) := by
  have hs : atomSpan ⟨2106,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2106,by decide⟩ = (⟨3490764173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2106,by decide⟩ = (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2106_0_0j0
  · exact n2106_0_0j1
  · exact n2106_0_0j2
  · exact n2106_0_0j3
  · exact n2106_0_0j4
  · exact n2106_0_0j5
  · exact n2106_0_0j6
  · exact n2106_0_0j7
  · exact n2106_0_0j8
  · exact n2106_0_0j9
  · exact n2106_0_0j10
private theorem n2107_0_0j0 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t0
private theorem n2107_0_0j1 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t1
private theorem n2107_0_0j2 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t2
private theorem n2107_0_0j3 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t3
private theorem n2107_0_0j5 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t5
private theorem n2107_0_0j6 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2107_0_0v (fun _ => activeSpan123) n2107_0_0t6
private theorem n2107_0_0j7 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t7
private theorem n2107_0_0j8 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t8
private theorem n2107_0_0j9 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2107_0_0v (by simp) n2107_0_0t9
private theorem n2107_0_0j4 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2107_valid endpointValue2108_valid endpointPass2107_4
private theorem n2107_0_0j10 : SpanFeatureComponent (atomOwner ⟨2107,by decide⟩) 123 (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) (⟨54544789,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2107_valid endpointValue2108_valid endpointPass2107_10
theorem atomReplay2107 : Numerics.SpanFeatureBounds (atomOwner ⟨2107,by decide⟩) (atomSpan ⟨2107,by decide⟩) (atomLeft ⟨2107,by decide⟩) (atomRight ⟨2107,by decide⟩) := by
  have hs : atomSpan ⟨2107,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2107,by decide⟩ = (⟨1034315643,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2107,by decide⟩ = (⟨54544789,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2107_0_0j0
  · exact n2107_0_0j1
  · exact n2107_0_0j2
  · exact n2107_0_0j3
  · exact n2107_0_0j4
  · exact n2107_0_0j5
  · exact n2107_0_0j6
  · exact n2107_0_0j7
  · exact n2107_0_0j8
  · exact n2107_0_0j9
  · exact n2107_0_0j10
private theorem n2108_0_0j0 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t0
private theorem n2108_0_0j1 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t1
private theorem n2108_0_0j2 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t2
private theorem n2108_0_0j3 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t3
private theorem n2108_0_0j5 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t5
private theorem n2108_0_0j6 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2108_0_0v (fun _ => activeSpan123) n2108_0_0t6
private theorem n2108_0_0j7 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t7
private theorem n2108_0_0j8 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t8
private theorem n2108_0_0j9 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2108_0_0v (by simp) n2108_0_0t9
private theorem n2108_0_0j4 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2108_valid endpointValue2109_valid endpointPass2108_4
private theorem n2108_0_0j10 : SpanFeatureComponent (atomOwner ⟨2108,by decide⟩) 123 (⟨54544789,88473600,by decide,by decide⟩ : ℚ) (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2108_valid endpointValue2109_valid endpointPass2108_10
theorem atomReplay2108 : Numerics.SpanFeatureBounds (atomOwner ⟨2108,by decide⟩) (atomSpan ⟨2108,by decide⟩) (atomLeft ⟨2108,by decide⟩) (atomRight ⟨2108,by decide⟩) := by
  have hs : atomSpan ⟨2108,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2108,by decide⟩ = (⟨54544789,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2108,by decide⟩ = (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2108_0_0j0
  · exact n2108_0_0j1
  · exact n2108_0_0j2
  · exact n2108_0_0j3
  · exact n2108_0_0j4
  · exact n2108_0_0j5
  · exact n2108_0_0j6
  · exact n2108_0_0j7
  · exact n2108_0_0j8
  · exact n2108_0_0j9
  · exact n2108_0_0j10
private theorem n2109_0_0j0 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t0
private theorem n2109_0_0j1 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t1
private theorem n2109_0_0j2 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t2
private theorem n2109_0_0j3 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t3
private theorem n2109_0_0j5 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t5
private theorem n2109_0_0j6 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2109_0_0v (fun _ => activeSpan123) n2109_0_0t6
private theorem n2109_0_0j7 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t7
private theorem n2109_0_0j8 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t8
private theorem n2109_0_0j9 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2109_0_0v (by simp) n2109_0_0t9
private theorem n2109_0_0j4 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2109_valid endpointValue2110_valid endpointPass2109_4
private theorem n2109_0_0j10 : SpanFeatureComponent (atomOwner ⟨2109,by decide⟩) 123 (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) (⟨129295153,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2109_valid endpointValue2110_valid endpointPass2109_10
theorem atomReplay2109 : Numerics.SpanFeatureBounds (atomOwner ⟨2109,by decide⟩) (atomSpan ⟨2109,by decide⟩) (atomLeft ⟨2109,by decide⟩) (atomRight ⟨2109,by decide⟩) := by
  have hs : atomSpan ⟨2109,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2109,by decide⟩ = (⟨27927342199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2109,by decide⟩ = (⟨129295153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2109_0_0j0
  · exact n2109_0_0j1
  · exact n2109_0_0j2
  · exact n2109_0_0j3
  · exact n2109_0_0j4
  · exact n2109_0_0j5
  · exact n2109_0_0j6
  · exact n2109_0_0j7
  · exact n2109_0_0j8
  · exact n2109_0_0j9
  · exact n2109_0_0j10
private theorem n2110_0_0j0 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t0
private theorem n2110_0_0j1 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t1
private theorem n2110_0_0j2 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t2
private theorem n2110_0_0j3 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t3
private theorem n2110_0_0j5 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t5
private theorem n2110_0_0j6 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2110_0_0v (fun _ => activeSpan123) n2110_0_0t6
private theorem n2110_0_0j7 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t7
private theorem n2110_0_0j8 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t8
private theorem n2110_0_0j9 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2110_0_0v (by simp) n2110_0_0t9
private theorem n2110_0_0j4 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2110_valid endpointValue2111_valid endpointPass2110_4
private theorem n2110_0_0j10 : SpanFeatureComponent (atomOwner ⟨2110,by decide⟩) 123 (⟨129295153,209715200,by decide,by decide⟩ : ℚ) (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2110_valid endpointValue2111_valid endpointPass2110_10
theorem atomReplay2110 : Numerics.SpanFeatureBounds (atomOwner ⟨2110,by decide⟩) (atomSpan ⟨2110,by decide⟩) (atomLeft ⟨2110,by decide⟩) (atomRight ⟨2110,by decide⟩) := by
  have hs : atomSpan ⟨2110,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2110,by decide⟩ = (⟨129295153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2110,by decide⟩ = (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2110_0_0j0
  · exact n2110_0_0j1
  · exact n2110_0_0j2
  · exact n2110_0_0j3
  · exact n2110_0_0j4
  · exact n2110_0_0j5
  · exact n2110_0_0j6
  · exact n2110_0_0j7
  · exact n2110_0_0j8
  · exact n2110_0_0j9
  · exact n2110_0_0j10
private theorem n2111_0_0j0 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t0
private theorem n2111_0_0j1 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t1
private theorem n2111_0_0j2 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t2
private theorem n2111_0_0j3 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t3
private theorem n2111_0_0j5 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t5
private theorem n2111_0_0j6 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2111_0_0v (fun _ => activeSpan123) n2111_0_0t6
private theorem n2111_0_0j7 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t7
private theorem n2111_0_0j8 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t8
private theorem n2111_0_0j9 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2111_0_0v (by simp) n2111_0_0t9
private theorem n2111_0_0j4 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2111_valid endpointValue2112_valid endpointPass2111_4
private theorem n2111_0_0j10 : SpanFeatureComponent (atomOwner ⟨2111,by decide⟩) 123 (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) (⟨436384009,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2111_valid endpointValue2112_valid endpointPass2111_10
theorem atomReplay2111 : Numerics.SpanFeatureBounds (atomOwner ⟨2111,by decide⟩) (atomSpan ⟨2111,by decide⟩) (atomLeft ⟨2111,by decide⟩) (atomRight ⟨2111,by decide⟩) := by
  have hs : atomSpan ⟨2111,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2111,by decide⟩ = (⟨27928164509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2111,by decide⟩ = (⟨436384009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2111_0_0j0
  · exact n2111_0_0j1
  · exact n2111_0_0j2
  · exact n2111_0_0j3
  · exact n2111_0_0j4
  · exact n2111_0_0j5
  · exact n2111_0_0j6
  · exact n2111_0_0j7
  · exact n2111_0_0j8
  · exact n2111_0_0j9
  · exact n2111_0_0j10

theorem replayPart65 : CoversIndices AtomReplayed 2080 2112 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2080 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2080
  · intro h
    exact atomReplay2081
  · intro h
    exact atomReplay2082
  · intro h
    exact atomReplay2083
  · intro h
    exact atomReplay2084
  · intro h
    exact atomReplay2085
  · intro h
    exact atomReplay2086
  · intro h
    exact atomReplay2087
  · intro h
    exact atomReplay2088
  · intro h
    exact atomReplay2089
  · intro h
    exact atomReplay2090
  · intro h
    exact atomReplay2091
  · intro h
    exact atomReplay2092
  · intro h
    exact atomReplay2093
  · intro h
    exact atomReplay2094
  · intro h
    exact atomReplay2095
  · intro h
    exact atomReplay2096
  · intro h
    exact atomReplay2097
  · intro h
    exact atomReplay2098
  · intro h
    exact atomReplay2099
  · intro h
    exact atomReplay2100
  · intro h
    exact atomReplay2101
  · intro h
    exact atomReplay2102
  · intro h
    exact atomReplay2103
  · intro h
    exact atomReplay2104
  · intro h
    exact atomReplay2105
  · intro h
    exact atomReplay2106
  · intro h
    exact atomReplay2107
  · intro h
    exact atomReplay2108
  · intro h
    exact atomReplay2109
  · intro h
    exact atomReplay2110
  · intro h
    exact atomReplay2111
end Frankl.CertificateFeature
