import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part061
import Frankl.CertificateFeatureReplay.Part059
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1952_0_0j0 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t0
private theorem n1952_0_0j1 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t1
private theorem n1952_0_0j2 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t2
private theorem n1952_0_0j3 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t3
private theorem n1952_0_0j5 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t5
private theorem n1952_0_0j6 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1952_0_0v (fun _ => activeSpan123) n1952_0_0t6
private theorem n1952_0_0j7 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t7
private theorem n1952_0_0j8 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t8
private theorem n1952_0_0j9 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1952_0_0v (by simp) n1952_0_0t9
private theorem n1952_0_0j4 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1952_valid endpointValue1953_valid endpointPass1952_4
private theorem n1952_0_0j10 : SpanFeatureComponent (atomOwner ⟨1952,by decide⟩) 123 (⟨435537089,707788800,by decide,by decide⟩ : ℚ) (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1952_valid endpointValue1953_valid endpointPass1952_10
theorem atomReplay1952 : Numerics.SpanFeatureBounds (atomOwner ⟨1952,by decide⟩) (atomSpan ⟨1952,by decide⟩) (atomLeft ⟨1952,by decide⟩) (atomRight ⟨1952,by decide⟩) := by
  have hs : atomSpan ⟨1952,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1952,by decide⟩ = (⟨435537089,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1952,by decide⟩ = (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1952_0_0j0
  · exact n1952_0_0j1
  · exact n1952_0_0j2
  · exact n1952_0_0j3
  · exact n1952_0_0j4
  · exact n1952_0_0j5
  · exact n1952_0_0j6
  · exact n1952_0_0j7
  · exact n1952_0_0j8
  · exact n1952_0_0j9
  · exact n1952_0_0j10
private theorem n1953_0_0j0 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t0
private theorem n1953_0_0j1 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t1
private theorem n1953_0_0j2 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t2
private theorem n1953_0_0j3 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t3
private theorem n1953_0_0j5 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t5
private theorem n1953_0_0j6 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1953_0_0v (fun _ => activeSpan123) n1953_0_0t6
private theorem n1953_0_0j7 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t7
private theorem n1953_0_0j8 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t8
private theorem n1953_0_0j9 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1953_0_0v (by simp) n1953_0_0t9
private theorem n1953_0_0j4 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1953_valid endpointValue1954_valid endpointPass1953_4
private theorem n1953_0_0j10 : SpanFeatureComponent (atomOwner ⟨1953,by decide⟩) 123 (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) (⟨129050259,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1953_valid endpointValue1954_valid endpointPass1953_10
theorem atomReplay1953 : Numerics.SpanFeatureBounds (atomOwner ⟨1953,by decide⟩) (atomSpan ⟨1953,by decide⟩) (atomLeft ⟨1953,by decide⟩) (atomRight ⟨1953,by decide⟩) := by
  have hs : atomSpan ⟨1953,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1953,by decide⟩ = (⟨27874614043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1953,by decide⟩ = (⟨129050259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1953_0_0j0
  · exact n1953_0_0j1
  · exact n1953_0_0j2
  · exact n1953_0_0j3
  · exact n1953_0_0j4
  · exact n1953_0_0j5
  · exact n1953_0_0j6
  · exact n1953_0_0j7
  · exact n1953_0_0j8
  · exact n1953_0_0j9
  · exact n1953_0_0j10
private theorem n1954_0_0j0 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t0
private theorem n1954_0_0j1 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t1
private theorem n1954_0_0j2 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t2
private theorem n1954_0_0j3 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t3
private theorem n1954_0_0j5 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t5
private theorem n1954_0_0j6 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1954_0_0v (fun _ => activeSpan123) n1954_0_0t6
private theorem n1954_0_0j7 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t7
private theorem n1954_0_0j8 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t8
private theorem n1954_0_0j9 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1954_0_0v (by simp) n1954_0_0t9
private theorem n1954_0_0j4 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1954_valid endpointValue1955_valid endpointPass1954_4
private theorem n1954_0_0j10 : SpanFeatureComponent (atomOwner ⟨1954,by decide⟩) 123 (⟨129050259,209715200,by decide,by decide⟩ : ℚ) (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1954_valid endpointValue1955_valid endpointPass1954_10
theorem atomReplay1954 : Numerics.SpanFeatureBounds (atomOwner ⟨1954,by decide⟩) (atomSpan ⟨1954,by decide⟩) (atomLeft ⟨1954,by decide⟩) (atomRight ⟨1954,by decide⟩) := by
  have hs : atomSpan ⟨1954,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1954,by decide⟩ = (⟨129050259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1954,by decide⟩ = (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1954_0_0j0
  · exact n1954_0_0j1
  · exact n1954_0_0j2
  · exact n1954_0_0j3
  · exact n1954_0_0j4
  · exact n1954_0_0j5
  · exact n1954_0_0j6
  · exact n1954_0_0j7
  · exact n1954_0_0j8
  · exact n1954_0_0j9
  · exact n1954_0_0j10
private theorem n1955_0_0j0 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t0
private theorem n1955_0_0j1 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t1
private theorem n1955_0_0j2 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t2
private theorem n1955_0_0j3 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t3
private theorem n1955_0_0j5 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t5
private theorem n1955_0_0j6 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1955_0_0v (fun _ => activeSpan123) n1955_0_0t6
private theorem n1955_0_0j7 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t7
private theorem n1955_0_0j8 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t8
private theorem n1955_0_0j9 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1955_0_0v (by simp) n1955_0_0t9
private theorem n1955_0_0j4 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1955_valid endpointValue1956_valid endpointPass1955_4
private theorem n1955_0_0j10 : SpanFeatureComponent (atomOwner ⟨1955,by decide⟩) 123 (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) (⟨3323,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1955_valid endpointValue1956_valid endpointPass1955_10
theorem atomReplay1955 : Numerics.SpanFeatureBounds (atomOwner ⟨1955,by decide⟩) (atomSpan ⟨1955,by decide⟩) (atomLeft ⟨1955,by decide⟩) (atomRight ⟨1955,by decide⟩) := by
  have hs : atomSpan ⟨1955,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1955,by decide⟩ = (⟨27875099393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1955,by decide⟩ = (⟨3323,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1955_0_0j0
  · exact n1955_0_0j1
  · exact n1955_0_0j2
  · exact n1955_0_0j3
  · exact n1955_0_0j4
  · exact n1955_0_0j5
  · exact n1955_0_0j6
  · exact n1955_0_0j7
  · exact n1955_0_0j8
  · exact n1955_0_0j9
  · exact n1955_0_0j10
private theorem n1956_0_0j0 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t0
private theorem n1956_0_0j1 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t1
private theorem n1956_0_0j2 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t2
private theorem n1956_0_0j3 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t3
private theorem n1956_0_0j5 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t5
private theorem n1956_0_0j6 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1956_0_0v (fun _ => activeSpan123) n1956_0_0t6
private theorem n1956_0_0j7 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t7
private theorem n1956_0_0j8 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t8
private theorem n1956_0_0j9 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1956_0_0v (by simp) n1956_0_0t9
private theorem n1956_0_0j4 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1956_valid endpointValue1957_valid endpointPass1956_4
private theorem n1956_0_0j10 : SpanFeatureComponent (atomOwner ⟨1956,by decide⟩) 123 (⟨3323,5400,by decide,by decide⟩ : ℚ) (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1956_valid endpointValue1957_valid endpointPass1956_10
theorem atomReplay1956 : Numerics.SpanFeatureBounds (atomOwner ⟨1956,by decide⟩) (atomSpan ⟨1956,by decide⟩) (atomLeft ⟨1956,by decide⟩) (atomRight ⟨1956,by decide⟩) := by
  have hs : atomSpan ⟨1956,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1956,by decide⟩ = (⟨3323,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1956,by decide⟩ = (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1956_0_0j0
  · exact n1956_0_0j1
  · exact n1956_0_0j2
  · exact n1956_0_0j3
  · exact n1956_0_0j4
  · exact n1956_0_0j5
  · exact n1956_0_0j6
  · exact n1956_0_0j7
  · exact n1956_0_0j8
  · exact n1956_0_0j9
  · exact n1956_0_0j10
private theorem n1957_0_0j0 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t0
private theorem n1957_0_0j1 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t1
private theorem n1957_0_0j2 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t2
private theorem n1957_0_0j3 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t3
private theorem n1957_0_0j5 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t5
private theorem n1957_0_0j6 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1957_0_0v (fun _ => activeSpan123) n1957_0_0t6
private theorem n1957_0_0j7 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t7
private theorem n1957_0_0j8 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t8
private theorem n1957_0_0j9 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1957_0_0v (by simp) n1957_0_0t9
private theorem n1957_0_0j4 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1957_valid endpointValue1958_valid endpointPass1957_4
private theorem n1957_0_0j10 : SpanFeatureComponent (atomOwner ⟨1957,by decide⟩) 123 (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1957_valid endpointValue1958_valid endpointPass1957_10
theorem atomReplay1957 : Numerics.SpanFeatureBounds (atomOwner ⟨1957,by decide⟩) (atomSpan ⟨1957,by decide⟩) (atomLeft ⟨1957,by decide⟩) (atomRight ⟨1957,by decide⟩) := by
  have hs : atomSpan ⟨1957,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1957,by decide⟩ = (⟨1032429293,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1957,by decide⟩ = (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1957_0_0j0
  · exact n1957_0_0j1
  · exact n1957_0_0j2
  · exact n1957_0_0j3
  · exact n1957_0_0j4
  · exact n1957_0_0j5
  · exact n1957_0_0j6
  · exact n1957_0_0j7
  · exact n1957_0_0j8
  · exact n1957_0_0j9
  · exact n1957_0_0j10
private theorem n1958_0_0j0 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t0
private theorem n1958_0_0j1 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t1
private theorem n1958_0_0j2 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t2
private theorem n1958_0_0j3 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t3
private theorem n1958_0_0j5 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t5
private theorem n1958_0_0j6 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1958_0_0v (fun _ => activeSpan123) n1958_0_0t6
private theorem n1958_0_0j7 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t7
private theorem n1958_0_0j8 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t8
private theorem n1958_0_0j9 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1958_0_0v (by simp) n1958_0_0t9
private theorem n1958_0_0j4 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1958_valid endpointValue1959_valid endpointPass1958_4
private theorem n1958_0_0j10 : SpanFeatureComponent (atomOwner ⟨1958,by decide⟩) 123 (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1958_valid endpointValue1959_valid endpointPass1958_10
theorem atomReplay1958 : Numerics.SpanFeatureBounds (atomOwner ⟨1958,by decide⟩) (atomSpan ⟨1958,by decide⟩) (atomLeft ⟨1958,by decide⟩) (atomRight ⟨1958,by decide⟩) := by
  have hs : atomSpan ⟨1958,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1958,by decide⟩ = (⟨3484479871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1958,by decide⟩ = (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1958_0_0j0
  · exact n1958_0_0j1
  · exact n1958_0_0j2
  · exact n1958_0_0j3
  · exact n1958_0_0j4
  · exact n1958_0_0j5
  · exact n1958_0_0j6
  · exact n1958_0_0j7
  · exact n1958_0_0j8
  · exact n1958_0_0j9
  · exact n1958_0_0j10
private theorem n1959_0_0j0 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t0
private theorem n1959_0_0j1 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t1
private theorem n1959_0_0j2 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t2
private theorem n1959_0_0j3 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t3
private theorem n1959_0_0j5 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t5
private theorem n1959_0_0j6 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1959_0_0v (fun _ => activeSpan123) n1959_0_0t6
private theorem n1959_0_0j7 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t7
private theorem n1959_0_0j8 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t8
private theorem n1959_0_0j9 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1959_0_0v (by simp) n1959_0_0t9
private theorem n1959_0_0j4 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1959_valid endpointValue1960_valid endpointPass1959_4
private theorem n1959_0_0j10 : SpanFeatureComponent (atomOwner ⟨1959,by decide⟩) 123 (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) (⟨16132141,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1959_valid endpointValue1960_valid endpointPass1959_10
theorem atomReplay1959 : Numerics.SpanFeatureBounds (atomOwner ⟨1959,by decide⟩) (atomSpan ⟨1959,by decide⟩) (atomLeft ⟨1959,by decide⟩) (atomRight ⟨1959,by decide⟩) := by
  have hs : atomSpan ⟨1959,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1959,by decide⟩ = (⟨27876088549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1959,by decide⟩ = (⟨16132141,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1959_0_0j0
  · exact n1959_0_0j1
  · exact n1959_0_0j2
  · exact n1959_0_0j3
  · exact n1959_0_0j4
  · exact n1959_0_0j5
  · exact n1959_0_0j6
  · exact n1959_0_0j7
  · exact n1959_0_0j8
  · exact n1959_0_0j9
  · exact n1959_0_0j10
private theorem n1960_0_0j0 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t0
private theorem n1960_0_0j1 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t1
private theorem n1960_0_0j2 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t2
private theorem n1960_0_0j3 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t3
private theorem n1960_0_0j5 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t5
private theorem n1960_0_0j6 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1960_0_0v (fun _ => activeSpan123) n1960_0_0t6
private theorem n1960_0_0j7 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t7
private theorem n1960_0_0j8 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t8
private theorem n1960_0_0j9 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1960_0_0v (by simp) n1960_0_0t9
private theorem n1960_0_0j4 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1960_valid endpointValue1961_valid endpointPass1960_4
private theorem n1960_0_0j10 : SpanFeatureComponent (atomOwner ⟨1960,by decide⟩) 123 (⟨16132141,26214400,by decide,by decide⟩ : ℚ) (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1960_valid endpointValue1961_valid endpointPass1960_10
theorem atomReplay1960 : Numerics.SpanFeatureBounds (atomOwner ⟨1960,by decide⟩) (atomSpan ⟨1960,by decide⟩) (atomLeft ⟨1960,by decide⟩) (atomRight ⟨1960,by decide⟩) := by
  have hs : atomSpan ⟨1960,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1960,by decide⟩ = (⟨16132141,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1960,by decide⟩ = (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1960_0_0j0
  · exact n1960_0_0j1
  · exact n1960_0_0j2
  · exact n1960_0_0j3
  · exact n1960_0_0j4
  · exact n1960_0_0j5
  · exact n1960_0_0j6
  · exact n1960_0_0j7
  · exact n1960_0_0j8
  · exact n1960_0_0j9
  · exact n1960_0_0j10
private theorem n1961_0_0j0 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t0
private theorem n1961_0_0j1 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t1
private theorem n1961_0_0j2 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t2
private theorem n1961_0_0j3 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t3
private theorem n1961_0_0j5 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t5
private theorem n1961_0_0j6 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1961_0_0v (fun _ => activeSpan123) n1961_0_0t6
private theorem n1961_0_0j7 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t7
private theorem n1961_0_0j8 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t8
private theorem n1961_0_0j9 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1961_0_0v (by simp) n1961_0_0t9
private theorem n1961_0_0j4 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1961_valid endpointValue1962_valid endpointPass1961_4
private theorem n1961_0_0j10 : SpanFeatureComponent (atomOwner ⟨1961,by decide⟩) 123 (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1961_valid endpointValue1962_valid endpointPass1961_10
theorem atomReplay1961 : Numerics.SpanFeatureBounds (atomOwner ⟨1961,by decide⟩) (atomSpan ⟨1961,by decide⟩) (atomLeft ⟨1961,by decide⟩) (atomRight ⟨1961,by decide⟩) := by
  have hs : atomSpan ⟨1961,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1961,by decide⟩ = (⟨27876592259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1961,by decide⟩ = (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1961_0_0j0
  · exact n1961_0_0j1
  · exact n1961_0_0j2
  · exact n1961_0_0j3
  · exact n1961_0_0j4
  · exact n1961_0_0j5
  · exact n1961_0_0j6
  · exact n1961_0_0j7
  · exact n1961_0_0j8
  · exact n1961_0_0j9
  · exact n1961_0_0j10
private theorem n1962_0_0j0 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t0
private theorem n1962_0_0j1 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t1
private theorem n1962_0_0j2 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t2
private theorem n1962_0_0j3 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t3
private theorem n1962_0_0j5 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t5
private theorem n1962_0_0j6 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1962_0_0v (fun _ => activeSpan123) n1962_0_0t6
private theorem n1962_0_0j7 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t7
private theorem n1962_0_0j8 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t8
private theorem n1962_0_0j9 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1962_0_0v (by simp) n1962_0_0t9
private theorem n1962_0_0j4 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1962_valid endpointValue1963_valid endpointPass1962_4
private theorem n1962_0_0j10 : SpanFeatureComponent (atomOwner ⟨1962,by decide⟩) 123 (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1962_valid endpointValue1963_valid endpointPass1962_10
theorem atomReplay1962 : Numerics.SpanFeatureBounds (atomOwner ⟨1962,by decide⟩) (atomSpan ⟨1962,by decide⟩) (atomLeft ⟨1962,by decide⟩) (atomRight ⟨1962,by decide⟩) := by
  have hs : atomSpan ⟨1962,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1962,by decide⟩ = (⟨3484605797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1962,by decide⟩ = (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1962_0_0j0
  · exact n1962_0_0j1
  · exact n1962_0_0j2
  · exact n1962_0_0j3
  · exact n1962_0_0j4
  · exact n1962_0_0j5
  · exact n1962_0_0j6
  · exact n1962_0_0j7
  · exact n1962_0_0j8
  · exact n1962_0_0j9
  · exact n1962_0_0j10
private theorem n1963_0_0j0 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t0
private theorem n1963_0_0j1 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t1
private theorem n1963_0_0j2 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t2
private theorem n1963_0_0j3 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t3
private theorem n1963_0_0j5 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t5
private theorem n1963_0_0j6 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1963_0_0v (fun _ => activeSpan123) n1963_0_0t6
private theorem n1963_0_0j7 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t7
private theorem n1963_0_0j8 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t8
private theorem n1963_0_0j9 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1963_0_0v (by simp) n1963_0_0t9
private theorem n1963_0_0j4 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1963_valid endpointValue1964_valid endpointPass1963_4
private theorem n1963_0_0j10 : SpanFeatureComponent (atomOwner ⟨1963,by decide⟩) 123 (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) (⟨54447967,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1963_valid endpointValue1964_valid endpointPass1963_10
theorem atomReplay1963 : Numerics.SpanFeatureBounds (atomOwner ⟨1963,by decide⟩) (atomSpan ⟨1963,by decide⟩) (atomLeft ⟨1963,by decide⟩) (atomRight ⟨1963,by decide⟩) := by
  have hs : atomSpan ⟨1963,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1963,by decide⟩ = (⟨1032485259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1963,by decide⟩ = (⟨54447967,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1963_0_0j0
  · exact n1963_0_0j1
  · exact n1963_0_0j2
  · exact n1963_0_0j3
  · exact n1963_0_0j4
  · exact n1963_0_0j5
  · exact n1963_0_0j6
  · exact n1963_0_0j7
  · exact n1963_0_0j8
  · exact n1963_0_0j9
  · exact n1963_0_0j10
private theorem n1964_0_0j0 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t0
private theorem n1964_0_0j1 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t1
private theorem n1964_0_0j2 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t2
private theorem n1964_0_0j3 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t3
private theorem n1964_0_0j5 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t5
private theorem n1964_0_0j6 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1964_0_0v (fun _ => activeSpan123) n1964_0_0t6
private theorem n1964_0_0j7 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t7
private theorem n1964_0_0j8 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t8
private theorem n1964_0_0j9 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1964_0_0v (by simp) n1964_0_0t9
private theorem n1964_0_0j4 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1964_valid endpointValue1965_valid endpointPass1964_4
private theorem n1964_0_0j10 : SpanFeatureComponent (atomOwner ⟨1964,by decide⟩) 123 (⟨54447967,88473600,by decide,by decide⟩ : ℚ) (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1964_valid endpointValue1965_valid endpointPass1964_10
theorem atomReplay1964 : Numerics.SpanFeatureBounds (atomOwner ⟨1964,by decide⟩) (atomSpan ⟨1964,by decide⟩) (atomLeft ⟨1964,by decide⟩) (atomRight ⟨1964,by decide⟩) := by
  have hs : atomSpan ⟨1964,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1964,by decide⟩ = (⟨54447967,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1964,by decide⟩ = (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1964_0_0j0
  · exact n1964_0_0j1
  · exact n1964_0_0j2
  · exact n1964_0_0j3
  · exact n1964_0_0j4
  · exact n1964_0_0j5
  · exact n1964_0_0j6
  · exact n1964_0_0j7
  · exact n1964_0_0j8
  · exact n1964_0_0j9
  · exact n1964_0_0j10
private theorem n1965_0_0j0 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t0
private theorem n1965_0_0j1 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t1
private theorem n1965_0_0j2 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t2
private theorem n1965_0_0j3 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t3
private theorem n1965_0_0j5 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t5
private theorem n1965_0_0j6 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1965_0_0v (fun _ => activeSpan123) n1965_0_0t6
private theorem n1965_0_0j7 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t7
private theorem n1965_0_0j8 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t8
private theorem n1965_0_0j9 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1965_0_0v (by simp) n1965_0_0t9
private theorem n1965_0_0j4 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1965_valid endpointValue1966_valid endpointPass1965_4
private theorem n1965_0_0j10 : SpanFeatureComponent (atomOwner ⟨1965,by decide⟩) 123 (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) (⟨129064249,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1965_valid endpointValue1966_valid endpointPass1965_10
theorem atomReplay1965 : Numerics.SpanFeatureBounds (atomOwner ⟨1965,by decide⟩) (atomSpan ⟨1965,by decide⟩) (atomLeft ⟨1965,by decide⟩) (atomRight ⟨1965,by decide⟩) := by
  have hs : atomSpan ⟨1965,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1965,by decide⟩ = (⟨27877617703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1965,by decide⟩ = (⟨129064249,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1965_0_0j0
  · exact n1965_0_0j1
  · exact n1965_0_0j2
  · exact n1965_0_0j3
  · exact n1965_0_0j4
  · exact n1965_0_0j5
  · exact n1965_0_0j6
  · exact n1965_0_0j7
  · exact n1965_0_0j8
  · exact n1965_0_0j9
  · exact n1965_0_0j10
private theorem n1966_0_0j0 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t0
private theorem n1966_0_0j1 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t1
private theorem n1966_0_0j2 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t2
private theorem n1966_0_0j3 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t3
private theorem n1966_0_0j5 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t5
private theorem n1966_0_0j6 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1966_0_0v (fun _ => activeSpan123) n1966_0_0t6
private theorem n1966_0_0j7 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t7
private theorem n1966_0_0j8 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t8
private theorem n1966_0_0j9 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1966_0_0v (by simp) n1966_0_0t9
private theorem n1966_0_0j4 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1966_valid endpointValue1967_valid endpointPass1966_4
private theorem n1966_0_0j10 : SpanFeatureComponent (atomOwner ⟨1966,by decide⟩) 123 (⟨129064249,209715200,by decide,by decide⟩ : ℚ) (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1966_valid endpointValue1967_valid endpointPass1966_10
theorem atomReplay1966 : Numerics.SpanFeatureBounds (atomOwner ⟨1966,by decide⟩) (atomSpan ⟨1966,by decide⟩) (atomLeft ⟨1966,by decide⟩) (atomRight ⟨1966,by decide⟩) := by
  have hs : atomSpan ⟨1966,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1966,by decide⟩ = (⟨129064249,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1966,by decide⟩ = (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1966_0_0j0
  · exact n1966_0_0j1
  · exact n1966_0_0j2
  · exact n1966_0_0j3
  · exact n1966_0_0j4
  · exact n1966_0_0j5
  · exact n1966_0_0j6
  · exact n1966_0_0j7
  · exact n1966_0_0j8
  · exact n1966_0_0j9
  · exact n1966_0_0j10
private theorem n1967_0_0j0 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t0
private theorem n1967_0_0j1 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t1
private theorem n1967_0_0j2 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t2
private theorem n1967_0_0j3 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t3
private theorem n1967_0_0j5 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t5
private theorem n1967_0_0j6 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1967_0_0v (fun _ => activeSpan123) n1967_0_0t6
private theorem n1967_0_0j7 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t7
private theorem n1967_0_0j8 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t8
private theorem n1967_0_0j9 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1967_0_0v (by simp) n1967_0_0t9
private theorem n1967_0_0j4 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1967_valid endpointValue1968_valid endpointPass1967_4
private theorem n1967_0_0j10 : SpanFeatureComponent (atomOwner ⟨1967,by decide⟩) 123 (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) (⟨435600037,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1967_valid endpointValue1968_valid endpointPass1967_10
theorem atomReplay1967 : Numerics.SpanFeatureBounds (atomOwner ⟨1967,by decide⟩) (atomSpan ⟨1967,by decide⟩) (atomLeft ⟨1967,by decide⟩) (atomRight ⟨1967,by decide⟩) := by
  have hs : atomSpan ⟨1967,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1967,by decide⟩ = (⟨27878139341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1967,by decide⟩ = (⟨435600037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1967_0_0j0
  · exact n1967_0_0j1
  · exact n1967_0_0j2
  · exact n1967_0_0j3
  · exact n1967_0_0j4
  · exact n1967_0_0j5
  · exact n1967_0_0j6
  · exact n1967_0_0j7
  · exact n1967_0_0j8
  · exact n1967_0_0j9
  · exact n1967_0_0j10
private theorem n1968_0_0j0 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t0
private theorem n1968_0_0j1 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t1
private theorem n1968_0_0j2 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t2
private theorem n1968_0_0j3 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t3
private theorem n1968_0_0j5 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t5
private theorem n1968_0_0j6 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1968_0_0v (fun _ => activeSpan123) n1968_0_0t6
private theorem n1968_0_0j7 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t7
private theorem n1968_0_0j8 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t8
private theorem n1968_0_0j9 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1968_0_0v (by simp) n1968_0_0t9
private theorem n1968_0_0j4 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1968_valid endpointValue1969_valid endpointPass1968_4
private theorem n1968_0_0j10 : SpanFeatureComponent (atomOwner ⟨1968,by decide⟩) 123 (⟨435600037,707788800,by decide,by decide⟩ : ℚ) (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1968_valid endpointValue1969_valid endpointPass1968_10
theorem atomReplay1968 : Numerics.SpanFeatureBounds (atomOwner ⟨1968,by decide⟩) (atomSpan ⟨1968,by decide⟩) (atomLeft ⟨1968,by decide⟩) (atomRight ⟨1968,by decide⟩) := by
  have hs : atomSpan ⟨1968,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1968,by decide⟩ = (⟨435600037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1968,by decide⟩ = (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1968_0_0j0
  · exact n1968_0_0j1
  · exact n1968_0_0j2
  · exact n1968_0_0j3
  · exact n1968_0_0j4
  · exact n1968_0_0j5
  · exact n1968_0_0j6
  · exact n1968_0_0j7
  · exact n1968_0_0j8
  · exact n1968_0_0j9
  · exact n1968_0_0j10
private theorem n1969_0_0j0 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t0
private theorem n1969_0_0j1 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t1
private theorem n1969_0_0j2 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t2
private theorem n1969_0_0j3 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t3
private theorem n1969_0_0j5 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t5
private theorem n1969_0_0j6 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1969_0_0v (fun _ => activeSpan123) n1969_0_0t6
private theorem n1969_0_0j7 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t7
private theorem n1969_0_0j8 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t8
private theorem n1969_0_0j9 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1969_0_0v (by simp) n1969_0_0t9
private theorem n1969_0_0j4 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1969_valid endpointValue1970_valid endpointPass1969_4
private theorem n1969_0_0j10 : SpanFeatureComponent (atomOwner ⟨1969,by decide⟩) 123 (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1969_valid endpointValue1970_valid endpointPass1969_10
theorem atomReplay1969 : Numerics.SpanFeatureBounds (atomOwner ⟨1969,by decide⟩) (atomSpan ⟨1969,by decide⟩) (atomLeft ⟨1969,by decide⟩) (atomRight ⟨1969,by decide⟩) := by
  have hs : atomSpan ⟨1969,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1969,by decide⟩ = (⟨1032543217,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1969,by decide⟩ = (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1969_0_0j0
  · exact n1969_0_0j1
  · exact n1969_0_0j2
  · exact n1969_0_0j3
  · exact n1969_0_0j4
  · exact n1969_0_0j5
  · exact n1969_0_0j6
  · exact n1969_0_0j7
  · exact n1969_0_0j8
  · exact n1969_0_0j9
  · exact n1969_0_0j10
private theorem n1970_0_0j0 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t0
private theorem n1970_0_0j1 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t1
private theorem n1970_0_0j2 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t2
private theorem n1970_0_0j3 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t3
private theorem n1970_0_0j5 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t5
private theorem n1970_0_0j6 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1970_0_0v (fun _ => activeSpan123) n1970_0_0t6
private theorem n1970_0_0j7 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t7
private theorem n1970_0_0j8 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t8
private theorem n1970_0_0j9 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1970_0_0v (by simp) n1970_0_0t9
private theorem n1970_0_0j4 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1970_valid endpointValue1971_valid endpointPass1970_4
private theorem n1970_0_0j10 : SpanFeatureComponent (atomOwner ⟨1970,by decide⟩) 123 (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1970_valid endpointValue1971_valid endpointPass1970_10
theorem atomReplay1970 : Numerics.SpanFeatureBounds (atomOwner ⟨1970,by decide⟩) (atomSpan ⟨1970,by decide⟩) (atomLeft ⟨1970,by decide⟩) (atomRight ⟨1970,by decide⟩) := by
  have hs : atomSpan ⟨1970,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1970,by decide⟩ = (⟨3484866601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1970,by decide⟩ = (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1970_0_0j0
  · exact n1970_0_0j1
  · exact n1970_0_0j2
  · exact n1970_0_0j3
  · exact n1970_0_0j4
  · exact n1970_0_0j5
  · exact n1970_0_0j6
  · exact n1970_0_0j7
  · exact n1970_0_0j8
  · exact n1970_0_0j9
  · exact n1970_0_0j10
private theorem n1971_0_0j0 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t0
private theorem n1971_0_0j1 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t1
private theorem n1971_0_0j2 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t2
private theorem n1971_0_0j3 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t3
private theorem n1971_0_0j5 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t5
private theorem n1971_0_0j6 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1971_0_0v (fun _ => activeSpan123) n1971_0_0t6
private theorem n1971_0_0j7 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t7
private theorem n1971_0_0j8 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t8
private theorem n1971_0_0j9 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1971_0_0v (by simp) n1971_0_0t9
private theorem n1971_0_0j4 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1971_valid endpointValue1972_valid endpointPass1971_4
private theorem n1971_0_0j10 : SpanFeatureComponent (atomOwner ⟨1971,by decide⟩) 123 (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) (⟨252093,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1971_valid endpointValue1972_valid endpointPass1971_10
theorem atomReplay1971 : Numerics.SpanFeatureBounds (atomOwner ⟨1971,by decide⟩) (atomSpan ⟨1971,by decide⟩) (atomLeft ⟨1971,by decide⟩) (atomRight ⟨1971,by decide⟩) := by
  have hs : atomSpan ⟨1971,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1971,by decide⟩ = (⟨27879200209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1971,by decide⟩ = (⟨252093,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1971_0_0j0
  · exact n1971_0_0j1
  · exact n1971_0_0j2
  · exact n1971_0_0j3
  · exact n1971_0_0j4
  · exact n1971_0_0j5
  · exact n1971_0_0j6
  · exact n1971_0_0j7
  · exact n1971_0_0j8
  · exact n1971_0_0j9
  · exact n1971_0_0j10
private theorem n1972_0_0j0 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t0
private theorem n1972_0_0j1 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t1
private theorem n1972_0_0j2 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t2
private theorem n1972_0_0j3 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t3
private theorem n1972_0_0j5 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t5
private theorem n1972_0_0j6 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1972_0_0v (fun _ => activeSpan123) n1972_0_0t6
private theorem n1972_0_0j7 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t7
private theorem n1972_0_0j8 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t8
private theorem n1972_0_0j9 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1972_0_0v (by simp) n1972_0_0t9
private theorem n1972_0_0j4 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1972_valid endpointValue1973_valid endpointPass1972_4
private theorem n1972_0_0j10 : SpanFeatureComponent (atomOwner ⟨1972,by decide⟩) 123 (⟨252093,409600,by decide,by decide⟩ : ℚ) (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1972_valid endpointValue1973_valid endpointPass1972_10
theorem atomReplay1972 : Numerics.SpanFeatureBounds (atomOwner ⟨1972,by decide⟩) (atomSpan ⟨1972,by decide⟩) (atomLeft ⟨1972,by decide⟩) (atomRight ⟨1972,by decide⟩) := by
  have hs : atomSpan ⟨1972,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1972,by decide⟩ = (⟨252093,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1972,by decide⟩ = (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1972_0_0j0
  · exact n1972_0_0j1
  · exact n1972_0_0j2
  · exact n1972_0_0j3
  · exact n1972_0_0j4
  · exact n1972_0_0j5
  · exact n1972_0_0j6
  · exact n1972_0_0j7
  · exact n1972_0_0j8
  · exact n1972_0_0j9
  · exact n1972_0_0j10
private theorem n1973_0_0j0 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t0
private theorem n1973_0_0j1 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t1
private theorem n1973_0_0j2 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t2
private theorem n1973_0_0j3 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t3
private theorem n1973_0_0j5 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t5
private theorem n1973_0_0j6 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1973_0_0v (fun _ => activeSpan123) n1973_0_0t6
private theorem n1973_0_0j7 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t7
private theorem n1973_0_0j8 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t8
private theorem n1973_0_0j9 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1973_0_0v (by simp) n1973_0_0t9
private theorem n1973_0_0j4 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1973_valid endpointValue1974_valid endpointPass1973_4
private theorem n1973_0_0j10 : SpanFeatureComponent (atomOwner ⟨1973,by decide⟩) 123 (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1973_valid endpointValue1974_valid endpointPass1973_10
theorem atomReplay1973 : Numerics.SpanFeatureBounds (atomOwner ⟨1973,by decide⟩) (atomSpan ⟨1973,by decide⟩) (atomLeft ⟨1973,by decide⟩) (atomRight ⟨1973,by decide⟩) := by
  have hs : atomSpan ⟨1973,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1973,by decide⟩ = (⟨27879739343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1973,by decide⟩ = (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1973_0_0j0
  · exact n1973_0_0j1
  · exact n1973_0_0j2
  · exact n1973_0_0j3
  · exact n1973_0_0j4
  · exact n1973_0_0j5
  · exact n1973_0_0j6
  · exact n1973_0_0j7
  · exact n1973_0_0j8
  · exact n1973_0_0j9
  · exact n1973_0_0j10
private theorem n1974_0_0j0 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t0
private theorem n1974_0_0j1 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t1
private theorem n1974_0_0j2 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t2
private theorem n1974_0_0j3 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t3
private theorem n1974_0_0j5 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t5
private theorem n1974_0_0j6 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1974_0_0v (fun _ => activeSpan123) n1974_0_0t6
private theorem n1974_0_0j7 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t7
private theorem n1974_0_0j8 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t8
private theorem n1974_0_0j9 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1974_0_0v (by simp) n1974_0_0t9
private theorem n1974_0_0j4 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1974_valid endpointValue1975_valid endpointPass1974_4
private theorem n1974_0_0j10 : SpanFeatureComponent (atomOwner ⟨1974,by decide⟩) 123 (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1974_valid endpointValue1975_valid endpointPass1974_10
theorem atomReplay1974 : Numerics.SpanFeatureBounds (atomOwner ⟨1974,by decide⟩) (atomSpan ⟨1974,by decide⟩) (atomLeft ⟨1974,by decide⟩) (atomRight ⟨1974,by decide⟩) := by
  have hs : atomSpan ⟨1974,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1974,by decide⟩ = (⟨3485001383,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1974,by decide⟩ = (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1974_0_0j0
  · exact n1974_0_0j1
  · exact n1974_0_0j2
  · exact n1974_0_0j3
  · exact n1974_0_0j4
  · exact n1974_0_0j5
  · exact n1974_0_0j6
  · exact n1974_0_0j7
  · exact n1974_0_0j8
  · exact n1974_0_0j9
  · exact n1974_0_0j10
private theorem n1975_0_0j0 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t0
private theorem n1975_0_0j1 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t1
private theorem n1975_0_0j2 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t2
private theorem n1975_0_0j3 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t3
private theorem n1975_0_0j5 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t5
private theorem n1975_0_0j6 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1975_0_0v (fun _ => activeSpan123) n1975_0_0t6
private theorem n1975_0_0j7 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t7
private theorem n1975_0_0j8 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t8
private theorem n1975_0_0j9 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1975_0_0v (by simp) n1975_0_0t9
private theorem n1975_0_0j4 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1975_valid endpointValue1976_valid endpointPass1975_4
private theorem n1975_0_0j10 : SpanFeatureComponent (atomOwner ⟨1975,by decide⟩) 123 (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) (⟨435633731,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1975_valid endpointValue1976_valid endpointPass1975_10
theorem atomReplay1975 : Numerics.SpanFeatureBounds (atomOwner ⟨1975,by decide⟩) (atomSpan ⟨1975,by decide⟩) (atomLeft ⟨1975,by decide⟩) (atomRight ⟨1975,by decide⟩) := by
  have hs : atomSpan ⟨1975,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1975,by decide⟩ = (⟨1032603119,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1975,by decide⟩ = (⟨435633731,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1975_0_0j0
  · exact n1975_0_0j1
  · exact n1975_0_0j2
  · exact n1975_0_0j3
  · exact n1975_0_0j4
  · exact n1975_0_0j5
  · exact n1975_0_0j6
  · exact n1975_0_0j7
  · exact n1975_0_0j8
  · exact n1975_0_0j9
  · exact n1975_0_0j10
private theorem n1976_0_0j0 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t0
private theorem n1976_0_0j1 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t1
private theorem n1976_0_0j2 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t2
private theorem n1976_0_0j3 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t3
private theorem n1976_0_0j5 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t5
private theorem n1976_0_0j6 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1976_0_0v (fun _ => activeSpan123) n1976_0_0t6
private theorem n1976_0_0j7 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t7
private theorem n1976_0_0j8 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t8
private theorem n1976_0_0j9 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1976_0_0v (by simp) n1976_0_0t9
private theorem n1976_0_0j4 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1976_valid endpointValue1977_valid endpointPass1976_4
private theorem n1976_0_0j10 : SpanFeatureComponent (atomOwner ⟨1976,by decide⟩) 123 (⟨435633731,707788800,by decide,by decide⟩ : ℚ) (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1976_valid endpointValue1977_valid endpointPass1976_10
theorem atomReplay1976 : Numerics.SpanFeatureBounds (atomOwner ⟨1976,by decide⟩) (atomSpan ⟨1976,by decide⟩) (atomLeft ⟨1976,by decide⟩) (atomRight ⟨1976,by decide⟩) := by
  have hs : atomSpan ⟨1976,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1976,by decide⟩ = (⟨435633731,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1976,by decide⟩ = (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1976_0_0j0
  · exact n1976_0_0j1
  · exact n1976_0_0j2
  · exact n1976_0_0j3
  · exact n1976_0_0j4
  · exact n1976_0_0j5
  · exact n1976_0_0j6
  · exact n1976_0_0j7
  · exact n1976_0_0j8
  · exact n1976_0_0j9
  · exact n1976_0_0j10
private theorem n1977_0_0j0 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t0
private theorem n1977_0_0j1 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t1
private theorem n1977_0_0j2 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t2
private theorem n1977_0_0j3 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t3
private theorem n1977_0_0j5 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t5
private theorem n1977_0_0j6 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1977_0_0v (fun _ => activeSpan123) n1977_0_0t6
private theorem n1977_0_0j7 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t7
private theorem n1977_0_0j8 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t8
private theorem n1977_0_0j9 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1977_0_0v (by simp) n1977_0_0t9
private theorem n1977_0_0j4 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1977_valid endpointValue1978_valid endpointPass1977_4
private theorem n1977_0_0j10 : SpanFeatureComponent (atomOwner ⟨1977,by decide⟩) 123 (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) (⟨129079223,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1977_valid endpointValue1978_valid endpointPass1977_10
theorem atomReplay1977 : Numerics.SpanFeatureBounds (atomOwner ⟨1977,by decide⟩) (atomSpan ⟨1977,by decide⟩) (atomLeft ⟨1977,by decide⟩) (atomRight ⟨1977,by decide⟩) := by
  have hs : atomSpan ⟨1977,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1977,by decide⟩ = (⟨27880834771,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1977,by decide⟩ = (⟨129079223,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1977_0_0j0
  · exact n1977_0_0j1
  · exact n1977_0_0j2
  · exact n1977_0_0j3
  · exact n1977_0_0j4
  · exact n1977_0_0j5
  · exact n1977_0_0j6
  · exact n1977_0_0j7
  · exact n1977_0_0j8
  · exact n1977_0_0j9
  · exact n1977_0_0j10
private theorem n1978_0_0j0 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t0
private theorem n1978_0_0j1 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t1
private theorem n1978_0_0j2 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t2
private theorem n1978_0_0j3 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t3
private theorem n1978_0_0j5 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t5
private theorem n1978_0_0j6 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1978_0_0v (fun _ => activeSpan123) n1978_0_0t6
private theorem n1978_0_0j7 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t7
private theorem n1978_0_0j8 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t8
private theorem n1978_0_0j9 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1978_0_0v (by simp) n1978_0_0t9
private theorem n1978_0_0j4 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1978_valid endpointValue1979_valid endpointPass1978_4
private theorem n1978_0_0j10 : SpanFeatureComponent (atomOwner ⟨1978,by decide⟩) 123 (⟨129079223,209715200,by decide,by decide⟩ : ℚ) (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1978_valid endpointValue1979_valid endpointPass1978_10
theorem atomReplay1978 : Numerics.SpanFeatureBounds (atomOwner ⟨1978,by decide⟩) (atomSpan ⟨1978,by decide⟩) (atomLeft ⟨1978,by decide⟩) (atomRight ⟨1978,by decide⟩) := by
  have hs : atomSpan ⟨1978,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1978,by decide⟩ = (⟨129079223,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1978,by decide⟩ = (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1978_0_0j0
  · exact n1978_0_0j1
  · exact n1978_0_0j2
  · exact n1978_0_0j3
  · exact n1978_0_0j4
  · exact n1978_0_0j5
  · exact n1978_0_0j6
  · exact n1978_0_0j7
  · exact n1978_0_0j8
  · exact n1978_0_0j9
  · exact n1978_0_0j10
private theorem n1979_0_0j0 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t0
private theorem n1979_0_0j1 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t1
private theorem n1979_0_0j2 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t2
private theorem n1979_0_0j3 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t3
private theorem n1979_0_0j5 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t5
private theorem n1979_0_0j6 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1979_0_0v (fun _ => activeSpan123) n1979_0_0t6
private theorem n1979_0_0j7 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t7
private theorem n1979_0_0j8 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t8
private theorem n1979_0_0j9 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1979_0_0v (by simp) n1979_0_0t9
private theorem n1979_0_0j4 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1979_valid endpointValue1980_valid endpointPass1979_4
private theorem n1979_0_0j10 : SpanFeatureComponent (atomOwner ⟨1979,by decide⟩) 123 (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) (⟨54456389,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1979_valid endpointValue1980_valid endpointPass1979_10
theorem atomReplay1979 : Numerics.SpanFeatureBounds (atomOwner ⟨1979,by decide⟩) (atomSpan ⟨1979,by decide⟩) (atomLeft ⟨1979,by decide⟩) (atomRight ⟨1979,by decide⟩) := by
  have hs : atomSpan ⟨1979,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1979,by decide⟩ = (⟨27881390969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1979,by decide⟩ = (⟨54456389,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1979_0_0j0
  · exact n1979_0_0j1
  · exact n1979_0_0j2
  · exact n1979_0_0j3
  · exact n1979_0_0j4
  · exact n1979_0_0j5
  · exact n1979_0_0j6
  · exact n1979_0_0j7
  · exact n1979_0_0j8
  · exact n1979_0_0j9
  · exact n1979_0_0j10
private theorem n1980_0_0j0 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t0
private theorem n1980_0_0j1 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t1
private theorem n1980_0_0j2 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t2
private theorem n1980_0_0j3 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t3
private theorem n1980_0_0j5 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t5
private theorem n1980_0_0j6 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1980_0_0v (fun _ => activeSpan123) n1980_0_0t6
private theorem n1980_0_0j7 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t7
private theorem n1980_0_0j8 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t8
private theorem n1980_0_0j9 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1980_0_0v (by simp) n1980_0_0t9
private theorem n1980_0_0j4 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1980_valid endpointValue1981_valid endpointPass1980_4
private theorem n1980_0_0j10 : SpanFeatureComponent (atomOwner ⟨1980,by decide⟩) 123 (⟨54456389,88473600,by decide,by decide⟩ : ℚ) (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1980_valid endpointValue1981_valid endpointPass1980_10
theorem atomReplay1980 : Numerics.SpanFeatureBounds (atomOwner ⟨1980,by decide⟩) (atomSpan ⟨1980,by decide⟩) (atomLeft ⟨1980,by decide⟩) (atomRight ⟨1980,by decide⟩) := by
  have hs : atomSpan ⟨1980,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1980,by decide⟩ = (⟨54456389,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1980,by decide⟩ = (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1980_0_0j0
  · exact n1980_0_0j1
  · exact n1980_0_0j2
  · exact n1980_0_0j3
  · exact n1980_0_0j4
  · exact n1980_0_0j5
  · exact n1980_0_0j6
  · exact n1980_0_0j7
  · exact n1980_0_0j8
  · exact n1980_0_0j9
  · exact n1980_0_0j10
private theorem n1981_0_0j0 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t0
private theorem n1981_0_0j1 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t1
private theorem n1981_0_0j2 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t2
private theorem n1981_0_0j3 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t3
private theorem n1981_0_0j5 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t5
private theorem n1981_0_0j6 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1981_0_0v (fun _ => activeSpan123) n1981_0_0t6
private theorem n1981_0_0j7 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t7
private theorem n1981_0_0j8 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t8
private theorem n1981_0_0j9 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1981_0_0v (by simp) n1981_0_0t9
private theorem n1981_0_0j4 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1981_valid endpointValue1982_valid endpointPass1981_4
private theorem n1981_0_0j10 : SpanFeatureComponent (atomOwner ⟨1981,by decide⟩) 123 (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1981_valid endpointValue1982_valid endpointPass1981_10
theorem atomReplay1981 : Numerics.SpanFeatureBounds (atomOwner ⟨1981,by decide⟩) (atomSpan ⟨1981,by decide⟩) (atomLeft ⟨1981,by decide⟩) (atomRight ⟨1981,by decide⟩) := by
  have hs : atomSpan ⟨1981,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1981,by decide⟩ = (⟨1032664917,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1981,by decide⟩ = (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1981_0_0j0
  · exact n1981_0_0j1
  · exact n1981_0_0j2
  · exact n1981_0_0j3
  · exact n1981_0_0j4
  · exact n1981_0_0j5
  · exact n1981_0_0j6
  · exact n1981_0_0j7
  · exact n1981_0_0j8
  · exact n1981_0_0j9
  · exact n1981_0_0j10
private theorem n1982_0_0j0 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t0
private theorem n1982_0_0j1 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t1
private theorem n1982_0_0j2 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t2
private theorem n1982_0_0j3 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t3
private theorem n1982_0_0j5 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t5
private theorem n1982_0_0j6 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1982_0_0v (fun _ => activeSpan123) n1982_0_0t6
private theorem n1982_0_0j7 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t7
private theorem n1982_0_0j8 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t8
private theorem n1982_0_0j9 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1982_0_0v (by simp) n1982_0_0t9
private theorem n1982_0_0j4 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1982_valid endpointValue1983_valid endpointPass1982_4
private theorem n1982_0_0j10 : SpanFeatureComponent (atomOwner ⟨1982,by decide⟩) 123 (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1982_valid endpointValue1983_valid endpointPass1982_10
theorem atomReplay1982 : Numerics.SpanFeatureBounds (atomOwner ⟨1982,by decide⟩) (atomSpan ⟨1982,by decide⟩) (atomLeft ⟨1982,by decide⟩) (atomRight ⟨1982,by decide⟩) := by
  have hs : atomSpan ⟨1982,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1982,by decide⟩ = (⟨3485279467,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1982,by decide⟩ = (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1982_0_0j0
  · exact n1982_0_0j1
  · exact n1982_0_0j2
  · exact n1982_0_0j3
  · exact n1982_0_0j4
  · exact n1982_0_0j5
  · exact n1982_0_0j6
  · exact n1982_0_0j7
  · exact n1982_0_0j8
  · exact n1982_0_0j9
  · exact n1982_0_0j10
private theorem n1983_0_0j0 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t0
private theorem n1983_0_0j1 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t1
private theorem n1983_0_0j2 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t2
private theorem n1983_0_0j3 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t3
private theorem n1983_0_0j5 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t5
private theorem n1983_0_0j6 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1983_0_0v (fun _ => activeSpan123) n1983_0_0t6
private theorem n1983_0_0j7 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t7
private theorem n1983_0_0j8 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t8
private theorem n1983_0_0j9 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1983_0_0v (by simp) n1983_0_0t9
private theorem n1983_0_0j4 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1983_valid endpointValue1984_valid endpointPass1983_4
private theorem n1983_0_0j10 : SpanFeatureComponent (atomOwner ⟨1983,by decide⟩) 123 (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) (⟨16135883,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1983_valid endpointValue1984_valid endpointPass1983_10
theorem atomReplay1983 : Numerics.SpanFeatureBounds (atomOwner ⟨1983,by decide⟩) (atomSpan ⟨1983,by decide⟩) (atomLeft ⟨1983,by decide⟩) (atomRight ⟨1983,by decide⟩) := by
  have hs : atomSpan ⟨1983,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1983,by decide⟩ = (⟨27882520093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1983,by decide⟩ = (⟨16135883,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1983_0_0j0
  · exact n1983_0_0j1
  · exact n1983_0_0j2
  · exact n1983_0_0j3
  · exact n1983_0_0j4
  · exact n1983_0_0j5
  · exact n1983_0_0j6
  · exact n1983_0_0j7
  · exact n1983_0_0j8
  · exact n1983_0_0j9
  · exact n1983_0_0j10

theorem replayPart61 : CoversIndices AtomReplayed 1952 1984 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1952 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1952
  · intro h
    exact atomReplay1953
  · intro h
    exact atomReplay1954
  · intro h
    exact atomReplay1955
  · intro h
    exact atomReplay1956
  · intro h
    exact atomReplay1957
  · intro h
    exact atomReplay1958
  · intro h
    exact atomReplay1959
  · intro h
    exact atomReplay1960
  · intro h
    exact atomReplay1961
  · intro h
    exact atomReplay1962
  · intro h
    exact atomReplay1963
  · intro h
    exact atomReplay1964
  · intro h
    exact atomReplay1965
  · intro h
    exact atomReplay1966
  · intro h
    exact atomReplay1967
  · intro h
    exact atomReplay1968
  · intro h
    exact atomReplay1969
  · intro h
    exact atomReplay1970
  · intro h
    exact atomReplay1971
  · intro h
    exact atomReplay1972
  · intro h
    exact atomReplay1973
  · intro h
    exact atomReplay1974
  · intro h
    exact atomReplay1975
  · intro h
    exact atomReplay1976
  · intro h
    exact atomReplay1977
  · intro h
    exact atomReplay1978
  · intro h
    exact atomReplay1979
  · intro h
    exact atomReplay1980
  · intro h
    exact atomReplay1981
  · intro h
    exact atomReplay1982
  · intro h
    exact atomReplay1983
end Frankl.CertificateFeature
