import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part198
import Frankl.CertificateFeatureReplay.Part196
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6336_0_0j0 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t0
private theorem n6336_0_0j1 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t1
private theorem n6336_0_0j2 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t2
private theorem n6336_0_0j3 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t3
private theorem n6336_0_0j5 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t5
private theorem n6336_0_0j6 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6336_0_0v (fun _ => activeSpan130) n6336_0_0t6
private theorem n6336_0_0j7 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t7
private theorem n6336_0_0j8 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t8
private theorem n6336_0_0j9 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6336_0_0v (by simp) n6336_0_0t9
private theorem n6336_0_0j4 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6336_valid endpointValue6337_valid endpointPass6336_4
private theorem n6336_0_0j10 : SpanFeatureComponent (atomOwner ⟨6336,by decide⟩) 130 (⟨461054789,707788800,by decide,by decide⟩ : ℚ) (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6336_valid endpointValue6337_valid endpointPass6336_10
theorem atomReplay6336 : Numerics.SpanFeatureBounds (atomOwner ⟨6336,by decide⟩) (atomSpan ⟨6336,by decide⟩) (atomLeft ⟨6336,by decide⟩) (atomRight ⟨6336,by decide⟩) := by
  have hs : atomSpan ⟨6336,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6336,by decide⟩ = (⟨461054789,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6336,by decide⟩ = (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6336_0_0j0
  · exact n6336_0_0j1
  · exact n6336_0_0j2
  · exact n6336_0_0j3
  · exact n6336_0_0j4
  · exact n6336_0_0j5
  · exact n6336_0_0j6
  · exact n6336_0_0j7
  · exact n6336_0_0j8
  · exact n6336_0_0j9
  · exact n6336_0_0j10
private theorem n6337_0_0j0 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t0
private theorem n6337_0_0j1 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t1
private theorem n6337_0_0j2 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t2
private theorem n6337_0_0j3 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t3
private theorem n6337_0_0j5 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t5
private theorem n6337_0_0j6 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6337_0_0v (fun _ => activeSpan130) n6337_0_0t6
private theorem n6337_0_0j7 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t7
private theorem n6337_0_0j8 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t8
private theorem n6337_0_0j9 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6337_0_0v (by simp) n6337_0_0t9
private theorem n6337_0_0j4 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6337_valid endpointValue6338_valid endpointPass6337_4
private theorem n6337_0_0j10 : SpanFeatureComponent (atomOwner ⟨6337,by decide⟩) 130 (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) (⟨27322511,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6337_valid endpointValue6338_valid endpointPass6337_10
theorem atomReplay6337 : Numerics.SpanFeatureBounds (atomOwner ⟨6337,by decide⟩) (atomSpan ⟨6337,by decide⟩) (atomLeft ⟨6337,by decide⟩) (atomRight ⟨6337,by decide⟩) := by
  have hs : atomSpan ⟨6337,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6337,by decide⟩ = (⟨29507908843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6337,by decide⟩ = (⟨27322511,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6337_0_0j0
  · exact n6337_0_0j1
  · exact n6337_0_0j2
  · exact n6337_0_0j3
  · exact n6337_0_0j4
  · exact n6337_0_0j5
  · exact n6337_0_0j6
  · exact n6337_0_0j7
  · exact n6337_0_0j8
  · exact n6337_0_0j9
  · exact n6337_0_0j10
private theorem n6338_0_0j0 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t0
private theorem n6338_0_0j1 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t1
private theorem n6338_0_0j2 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t2
private theorem n6338_0_0j3 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t3
private theorem n6338_0_0j5 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t5
private theorem n6338_0_0j6 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6338_0_0v (fun _ => activeSpan130) n6338_0_0t6
private theorem n6338_0_0j7 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t7
private theorem n6338_0_0j8 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t8
private theorem n6338_0_0j9 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6338_0_0v (by simp) n6338_0_0t9
private theorem n6338_0_0j4 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6338_valid endpointValue6339_valid endpointPass6338_4
private theorem n6338_0_0j10 : SpanFeatureComponent (atomOwner ⟨6338,by decide⟩) 130 (⟨27322511,41943040,by decide,by decide⟩ : ℚ) (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6338_valid endpointValue6339_valid endpointPass6338_10
theorem atomReplay6338 : Numerics.SpanFeatureBounds (atomOwner ⟨6338,by decide⟩) (atomSpan ⟨6338,by decide⟩) (atomLeft ⟨6338,by decide⟩) (atomRight ⟨6338,by decide⟩) := by
  have hs : atomSpan ⟨6338,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6338,by decide⟩ = (⟨27322511,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6338,by decide⟩ = (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6338_0_0j0
  · exact n6338_0_0j1
  · exact n6338_0_0j2
  · exact n6338_0_0j3
  · exact n6338_0_0j4
  · exact n6338_0_0j5
  · exact n6338_0_0j6
  · exact n6338_0_0j7
  · exact n6338_0_0j8
  · exact n6338_0_0j9
  · exact n6338_0_0j10
private theorem n6339_0_0j0 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t0
private theorem n6339_0_0j1 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t1
private theorem n6339_0_0j2 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t2
private theorem n6339_0_0j3 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t3
private theorem n6339_0_0j5 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t5
private theorem n6339_0_0j6 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6339_0_0v (fun _ => activeSpan130) n6339_0_0t6
private theorem n6339_0_0j7 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t7
private theorem n6339_0_0j8 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t8
private theorem n6339_0_0j9 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6339_0_0v (by simp) n6339_0_0t9
private theorem n6339_0_0j4 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6339_valid endpointValue6340_valid endpointPass6339_4
private theorem n6339_0_0j10 : SpanFeatureComponent (atomOwner ⟨6339,by decide⟩) 130 (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) (⟨288175,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6339_valid endpointValue6340_valid endpointPass6339_10
theorem atomReplay6339 : Numerics.SpanFeatureBounds (atomOwner ⟨6339,by decide⟩) (atomSpan ⟨6339,by decide⟩) (atomLeft ⟨6339,by decide⟩) (atomRight ⟨6339,by decide⟩) := by
  have hs : atomSpan ⟨6339,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6339,by decide⟩ = (⟨29508715601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6339,by decide⟩ = (⟨288175,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6339_0_0j0
  · exact n6339_0_0j1
  · exact n6339_0_0j2
  · exact n6339_0_0j3
  · exact n6339_0_0j4
  · exact n6339_0_0j5
  · exact n6339_0_0j6
  · exact n6339_0_0j7
  · exact n6339_0_0j8
  · exact n6339_0_0j9
  · exact n6339_0_0j10
private theorem n6340_0_0j0 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t0
private theorem n6340_0_0j1 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t1
private theorem n6340_0_0j2 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t2
private theorem n6340_0_0j3 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t3
private theorem n6340_0_0j5 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t5
private theorem n6340_0_0j6 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6340_0_0v (fun _ => activeSpan130) n6340_0_0t6
private theorem n6340_0_0j7 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t7
private theorem n6340_0_0j8 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t8
private theorem n6340_0_0j9 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6340_0_0v (by simp) n6340_0_0t9
private theorem n6340_0_0j4 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6340_valid endpointValue6341_valid endpointPass6340_4
private theorem n6340_0_0j10 : SpanFeatureComponent (atomOwner ⟨6340,by decide⟩) 130 (⟨288175,442368,by decide,by decide⟩ : ℚ) (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6340_valid endpointValue6341_valid endpointPass6340_10
theorem atomReplay6340 : Numerics.SpanFeatureBounds (atomOwner ⟨6340,by decide⟩) (atomSpan ⟨6340,by decide⟩) (atomLeft ⟨6340,by decide⟩) (atomRight ⟨6340,by decide⟩) := by
  have hs : atomSpan ⟨6340,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6340,by decide⟩ = (⟨288175,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6340,by decide⟩ = (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6340_0_0j0
  · exact n6340_0_0j1
  · exact n6340_0_0j2
  · exact n6340_0_0j3
  · exact n6340_0_0j4
  · exact n6340_0_0j5
  · exact n6340_0_0j6
  · exact n6340_0_0j7
  · exact n6340_0_0j8
  · exact n6340_0_0j9
  · exact n6340_0_0j10
private theorem n6341_0_0j0 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t0
private theorem n6341_0_0j1 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t1
private theorem n6341_0_0j2 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t2
private theorem n6341_0_0j3 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t3
private theorem n6341_0_0j5 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t5
private theorem n6341_0_0j6 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6341_0_0v (fun _ => activeSpan130) n6341_0_0t6
private theorem n6341_0_0j7 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t7
private theorem n6341_0_0j8 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t8
private theorem n6341_0_0j9 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6341_0_0v (by simp) n6341_0_0t9
private theorem n6341_0_0j4 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6341_valid endpointValue6342_valid endpointPass6341_4
private theorem n6341_0_0j10 : SpanFeatureComponent (atomOwner ⟨6341,by decide⟩) 130 (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6341_valid endpointValue6342_valid endpointPass6341_10
theorem atomReplay6341 : Numerics.SpanFeatureBounds (atomOwner ⟨6341,by decide⟩) (atomSpan ⟨6341,by decide⟩) (atomLeft ⟨6341,by decide⟩) (atomRight ⟨6341,by decide⟩) := by
  have hs : atomSpan ⟨6341,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6341,by decide⟩ = (⟨1092945373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6341,by decide⟩ = (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6341_0_0j0
  · exact n6341_0_0j1
  · exact n6341_0_0j2
  · exact n6341_0_0j3
  · exact n6341_0_0j4
  · exact n6341_0_0j5
  · exact n6341_0_0j6
  · exact n6341_0_0j7
  · exact n6341_0_0j8
  · exact n6341_0_0j9
  · exact n6341_0_0j10
private theorem n6342_0_0j0 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t0
private theorem n6342_0_0j1 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t1
private theorem n6342_0_0j2 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t2
private theorem n6342_0_0j3 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t3
private theorem n6342_0_0j5 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t5
private theorem n6342_0_0j6 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6342_0_0v (fun _ => activeSpan130) n6342_0_0t6
private theorem n6342_0_0j7 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t7
private theorem n6342_0_0j8 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t8
private theorem n6342_0_0j9 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6342_0_0v (by simp) n6342_0_0t9
private theorem n6342_0_0j4 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6342_valid endpointValue6343_valid endpointPass6342_4
private theorem n6342_0_0j10 : SpanFeatureComponent (atomOwner ⟨6342,by decide⟩) 130 (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6342_valid endpointValue6343_valid endpointPass6342_10
theorem atomReplay6342 : Numerics.SpanFeatureBounds (atomOwner ⟨6342,by decide⟩) (atomSpan ⟨6342,by decide⟩) (atomLeft ⟨6342,by decide⟩) (atomRight ⟨6342,by decide⟩) := by
  have hs : atomSpan ⟨6342,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6342,by decide⟩ = (⟨3688741351,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6342,by decide⟩ = (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6342_0_0j0
  · exact n6342_0_0j1
  · exact n6342_0_0j2
  · exact n6342_0_0j3
  · exact n6342_0_0j4
  · exact n6342_0_0j5
  · exact n6342_0_0j6
  · exact n6342_0_0j7
  · exact n6342_0_0j8
  · exact n6342_0_0j9
  · exact n6342_0_0j10
private theorem n6343_0_0j0 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t0
private theorem n6343_0_0j1 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t1
private theorem n6343_0_0j2 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t2
private theorem n6343_0_0j3 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t3
private theorem n6343_0_0j5 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t5
private theorem n6343_0_0j6 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6343_0_0v (fun _ => activeSpan130) n6343_0_0t6
private theorem n6343_0_0j7 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t7
private theorem n6343_0_0j8 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t8
private theorem n6343_0_0j9 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6343_0_0v (by simp) n6343_0_0t9
private theorem n6343_0_0j4 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6343_valid endpointValue6344_valid endpointPass6343_4
private theorem n6343_0_0j10 : SpanFeatureComponent (atomOwner ⟨6343,by decide⟩) 130 (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) (⟨17077977,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6343_valid endpointValue6344_valid endpointPass6343_10
theorem atomReplay6343 : Numerics.SpanFeatureBounds (atomOwner ⟨6343,by decide⟩) (atomSpan ⟨6343,by decide⟩) (atomLeft ⟨6343,by decide⟩) (atomRight ⟨6343,by decide⟩) := by
  have hs : atomSpan ⟨6343,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6343,by decide⟩ = (⟨5902067441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6343,by decide⟩ = (⟨17077977,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6343_0_0j0
  · exact n6343_0_0j1
  · exact n6343_0_0j2
  · exact n6343_0_0j3
  · exact n6343_0_0j4
  · exact n6343_0_0j5
  · exact n6343_0_0j6
  · exact n6343_0_0j7
  · exact n6343_0_0j8
  · exact n6343_0_0j9
  · exact n6343_0_0j10
private theorem n6344_0_0j0 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t0
private theorem n6344_0_0j1 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t1
private theorem n6344_0_0j2 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t2
private theorem n6344_0_0j3 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t3
private theorem n6344_0_0j5 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t5
private theorem n6344_0_0j6 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6344_0_0v (fun _ => activeSpan130) n6344_0_0t6
private theorem n6344_0_0j7 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t7
private theorem n6344_0_0j8 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t8
private theorem n6344_0_0j9 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6344_0_0v (by simp) n6344_0_0t9
private theorem n6344_0_0j4 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6344_valid endpointValue6345_valid endpointPass6344_4
private theorem n6344_0_0j10 : SpanFeatureComponent (atomOwner ⟨6344,by decide⟩) 130 (⟨17077977,26214400,by decide,by decide⟩ : ℚ) (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6344_valid endpointValue6345_valid endpointPass6344_10
theorem atomReplay6344 : Numerics.SpanFeatureBounds (atomOwner ⟨6344,by decide⟩) (atomSpan ⟨6344,by decide⟩) (atomLeft ⟨6344,by decide⟩) (atomRight ⟨6344,by decide⟩) := by
  have hs : atomSpan ⟨6344,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6344,by decide⟩ = (⟨17077977,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6344,by decide⟩ = (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6344_0_0j0
  · exact n6344_0_0j1
  · exact n6344_0_0j2
  · exact n6344_0_0j3
  · exact n6344_0_0j4
  · exact n6344_0_0j5
  · exact n6344_0_0j6
  · exact n6344_0_0j7
  · exact n6344_0_0j8
  · exact n6344_0_0j9
  · exact n6344_0_0j10
private theorem n6345_0_0j0 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t0
private theorem n6345_0_0j1 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t1
private theorem n6345_0_0j2 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t2
private theorem n6345_0_0j3 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t3
private theorem n6345_0_0j5 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t5
private theorem n6345_0_0j6 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6345_0_0v (fun _ => activeSpan130) n6345_0_0t6
private theorem n6345_0_0j7 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t7
private theorem n6345_0_0j8 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t8
private theorem n6345_0_0j9 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6345_0_0v (by simp) n6345_0_0t9
private theorem n6345_0_0j4 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6345_valid endpointValue6346_valid endpointPass6345_4
private theorem n6345_0_0j10 : SpanFeatureComponent (atomOwner ⟨6345,by decide⟩) 130 (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6345_valid endpointValue6346_valid endpointPass6345_10
theorem atomReplay6345 : Numerics.SpanFeatureBounds (atomOwner ⟨6345,by decide⟩) (atomSpan ⟨6345,by decide⟩) (atomLeft ⟨6345,by decide⟩) (atomRight ⟨6345,by decide⟩) := by
  have hs : atomSpan ⟨6345,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6345,by decide⟩ = (⟨5902230391,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6345,by decide⟩ = (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6345_0_0j0
  · exact n6345_0_0j1
  · exact n6345_0_0j2
  · exact n6345_0_0j3
  · exact n6345_0_0j4
  · exact n6345_0_0j5
  · exact n6345_0_0j6
  · exact n6345_0_0j7
  · exact n6345_0_0j8
  · exact n6345_0_0j9
  · exact n6345_0_0j10
private theorem n6346_0_0j0 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t0
private theorem n6346_0_0j1 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t1
private theorem n6346_0_0j2 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t2
private theorem n6346_0_0j3 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t3
private theorem n6346_0_0j5 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t5
private theorem n6346_0_0j6 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6346_0_0v (fun _ => activeSpan130) n6346_0_0t6
private theorem n6346_0_0j7 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t7
private theorem n6346_0_0j8 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t8
private theorem n6346_0_0j9 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6346_0_0v (by simp) n6346_0_0t9
private theorem n6346_0_0j4 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6346_valid endpointValue6347_valid endpointPass6346_4
private theorem n6346_0_0j10 : SpanFeatureComponent (atomOwner ⟨6346,by decide⟩) 130 (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6346_valid endpointValue6347_valid endpointPass6346_10
theorem atomReplay6346 : Numerics.SpanFeatureBounds (atomOwner ⟨6346,by decide⟩) (atomSpan ⟨6346,by decide⟩) (atomLeft ⟨6346,by decide⟩) (atomRight ⟨6346,by decide⟩) := by
  have hs : atomSpan ⟨6346,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6346,by decide⟩ = (⟨3688945037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6346,by decide⟩ = (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6346_0_0j0
  · exact n6346_0_0j1
  · exact n6346_0_0j2
  · exact n6346_0_0j3
  · exact n6346_0_0j4
  · exact n6346_0_0j5
  · exact n6346_0_0j6
  · exact n6346_0_0j7
  · exact n6346_0_0j8
  · exact n6346_0_0j9
  · exact n6346_0_0j10
private theorem n6347_0_0j0 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t0
private theorem n6347_0_0j1 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t1
private theorem n6347_0_0j2 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t2
private theorem n6347_0_0j3 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t3
private theorem n6347_0_0j5 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t5
private theorem n6347_0_0j6 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6347_0_0v (fun _ => activeSpan130) n6347_0_0t6
private theorem n6347_0_0j7 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t7
private theorem n6347_0_0j8 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t8
private theorem n6347_0_0j9 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6347_0_0v (by simp) n6347_0_0t9
private theorem n6347_0_0j4 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6347_valid endpointValue6348_valid endpointPass6347_4
private theorem n6347_0_0j10 : SpanFeatureComponent (atomOwner ⟨6347,by decide⟩) 130 (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) (⟨11528273,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6347_valid endpointValue6348_valid endpointPass6347_10
theorem atomReplay6347 : Numerics.SpanFeatureBounds (atomOwner ⟨6347,by decide⟩) (atomSpan ⟨6347,by decide⟩) (atomLeft ⟨6347,by decide⟩) (atomRight ⟨6347,by decide⟩) := by
  have hs : atomSpan ⟨6347,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6347,by decide⟩ = (⟨1093035899,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6347,by decide⟩ = (⟨11528273,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6347_0_0j0
  · exact n6347_0_0j1
  · exact n6347_0_0j2
  · exact n6347_0_0j3
  · exact n6347_0_0j4
  · exact n6347_0_0j5
  · exact n6347_0_0j6
  · exact n6347_0_0j7
  · exact n6347_0_0j8
  · exact n6347_0_0j9
  · exact n6347_0_0j10
private theorem n6348_0_0j0 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t0
private theorem n6348_0_0j1 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t1
private theorem n6348_0_0j2 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t2
private theorem n6348_0_0j3 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t3
private theorem n6348_0_0j5 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t5
private theorem n6348_0_0j6 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6348_0_0v (fun _ => activeSpan130) n6348_0_0t6
private theorem n6348_0_0j7 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t7
private theorem n6348_0_0j8 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t8
private theorem n6348_0_0j9 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6348_0_0v (by simp) n6348_0_0t9
private theorem n6348_0_0j4 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6348_valid endpointValue6349_valid endpointPass6348_4
private theorem n6348_0_0j10 : SpanFeatureComponent (atomOwner ⟨6348,by decide⟩) 130 (⟨11528273,17694720,by decide,by decide⟩ : ℚ) (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6348_valid endpointValue6349_valid endpointPass6348_10
theorem atomReplay6348 : Numerics.SpanFeatureBounds (atomOwner ⟨6348,by decide⟩) (atomSpan ⟨6348,by decide⟩) (atomLeft ⟨6348,by decide⟩) (atomRight ⟨6348,by decide⟩) := by
  have hs : atomSpan ⟨6348,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6348,by decide⟩ = (⟨11528273,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6348,by decide⟩ = (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6348_0_0j0
  · exact n6348_0_0j1
  · exact n6348_0_0j2
  · exact n6348_0_0j3
  · exact n6348_0_0j4
  · exact n6348_0_0j5
  · exact n6348_0_0j6
  · exact n6348_0_0j7
  · exact n6348_0_0j8
  · exact n6348_0_0j9
  · exact n6348_0_0j10
private theorem n6349_0_0j0 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t0
private theorem n6349_0_0j1 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t1
private theorem n6349_0_0j2 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t2
private theorem n6349_0_0j3 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t3
private theorem n6349_0_0j5 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t5
private theorem n6349_0_0j6 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6349_0_0v (fun _ => activeSpan130) n6349_0_0t6
private theorem n6349_0_0j7 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t7
private theorem n6349_0_0j8 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t8
private theorem n6349_0_0j9 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6349_0_0v (by simp) n6349_0_0t9
private theorem n6349_0_0j4 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6349_valid endpointValue6350_valid endpointPass6349_4
private theorem n6349_0_0j10 : SpanFeatureComponent (atomOwner ⟨6349,by decide⟩) 130 (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) (⟨27327037,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6349_valid endpointValue6350_valid endpointPass6349_10
theorem atomReplay6349 : Numerics.SpanFeatureBounds (atomOwner ⟨6349,by decide⟩) (atomSpan ⟨6349,by decide⟩) (atomLeft ⟨6349,by decide⟩) (atomRight ⟨6349,by decide⟩) := by
  have hs : atomSpan ⟨6349,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6349,by decide⟩ = (⟨29512789111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6349,by decide⟩ = (⟨27327037,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6349_0_0j0
  · exact n6349_0_0j1
  · exact n6349_0_0j2
  · exact n6349_0_0j3
  · exact n6349_0_0j4
  · exact n6349_0_0j5
  · exact n6349_0_0j6
  · exact n6349_0_0j7
  · exact n6349_0_0j8
  · exact n6349_0_0j9
  · exact n6349_0_0j10
private theorem n6350_0_0j0 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t0
private theorem n6350_0_0j1 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t1
private theorem n6350_0_0j2 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t2
private theorem n6350_0_0j3 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t3
private theorem n6350_0_0j5 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t5
private theorem n6350_0_0j6 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6350_0_0v (fun _ => activeSpan130) n6350_0_0t6
private theorem n6350_0_0j7 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t7
private theorem n6350_0_0j8 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t8
private theorem n6350_0_0j9 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6350_0_0v (by simp) n6350_0_0t9
private theorem n6350_0_0j4 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6350_valid endpointValue6351_valid endpointPass6350_4
private theorem n6350_0_0j10 : SpanFeatureComponent (atomOwner ⟨6350,by decide⟩) 130 (⟨27327037,41943040,by decide,by decide⟩ : ℚ) (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6350_valid endpointValue6351_valid endpointPass6350_10
theorem atomReplay6350 : Numerics.SpanFeatureBounds (atomOwner ⟨6350,by decide⟩) (atomSpan ⟨6350,by decide⟩) (atomLeft ⟨6350,by decide⟩) (atomRight ⟨6350,by decide⟩) := by
  have hs : atomSpan ⟨6350,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6350,by decide⟩ = (⟨27327037,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6350,by decide⟩ = (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6350_0_0j0
  · exact n6350_0_0j1
  · exact n6350_0_0j2
  · exact n6350_0_0j3
  · exact n6350_0_0j4
  · exact n6350_0_0j5
  · exact n6350_0_0j6
  · exact n6350_0_0j7
  · exact n6350_0_0j8
  · exact n6350_0_0j9
  · exact n6350_0_0j10
private theorem n6351_0_0j0 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t0
private theorem n6351_0_0j1 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t1
private theorem n6351_0_0j2 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t2
private theorem n6351_0_0j3 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t3
private theorem n6351_0_0j5 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t5
private theorem n6351_0_0j6 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6351_0_0v (fun _ => activeSpan130) n6351_0_0t6
private theorem n6351_0_0j7 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t7
private theorem n6351_0_0j8 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t8
private theorem n6351_0_0j9 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6351_0_0v (by simp) n6351_0_0t9
private theorem n6351_0_0j4 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6351_valid endpointValue6352_valid endpointPass6351_4
private theorem n6351_0_0j10 : SpanFeatureComponent (atomOwner ⟨6351,by decide⟩) 130 (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) (⟨461156617,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6351_valid endpointValue6352_valid endpointPass6351_10
theorem atomReplay6351 : Numerics.SpanFeatureBounds (atomOwner ⟨6351,by decide⟩) (atomSpan ⟨6351,by decide⟩) (atomLeft ⟨6351,by decide⟩) (atomRight ⟨6351,by decide⟩) := by
  have hs : atomSpan ⟨6351,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6351,by decide⟩ = (⟨29513611421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6351,by decide⟩ = (⟨461156617,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6351_0_0j0
  · exact n6351_0_0j1
  · exact n6351_0_0j2
  · exact n6351_0_0j3
  · exact n6351_0_0j4
  · exact n6351_0_0j5
  · exact n6351_0_0j6
  · exact n6351_0_0j7
  · exact n6351_0_0j8
  · exact n6351_0_0j9
  · exact n6351_0_0j10
private theorem n6352_0_0j0 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t0
private theorem n6352_0_0j1 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t1
private theorem n6352_0_0j2 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t2
private theorem n6352_0_0j3 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t3
private theorem n6352_0_0j5 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t5
private theorem n6352_0_0j6 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6352_0_0v (fun _ => activeSpan130) n6352_0_0t6
private theorem n6352_0_0j7 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t7
private theorem n6352_0_0j8 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t8
private theorem n6352_0_0j9 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6352_0_0v (by simp) n6352_0_0t9
private theorem n6352_0_0j4 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6352_valid endpointValue6353_valid endpointPass6352_4
private theorem n6352_0_0j10 : SpanFeatureComponent (atomOwner ⟨6352,by decide⟩) 130 (⟨461156617,707788800,by decide,by decide⟩ : ℚ) (⟨218625453,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6352_valid endpointValue6353_valid endpointPass6352_10
theorem atomReplay6352 : Numerics.SpanFeatureBounds (atomOwner ⟨6352,by decide⟩) (atomSpan ⟨6352,by decide⟩) (atomLeft ⟨6352,by decide⟩) (atomRight ⟨6352,by decide⟩) := by
  have hs : atomSpan ⟨6352,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6352,by decide⟩ = (⟨461156617,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6352,by decide⟩ = (⟨218625453,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6352_0_0j0
  · exact n6352_0_0j1
  · exact n6352_0_0j2
  · exact n6352_0_0j3
  · exact n6352_0_0j4
  · exact n6352_0_0j5
  · exact n6352_0_0j6
  · exact n6352_0_0j7
  · exact n6352_0_0j8
  · exact n6352_0_0j9
  · exact n6352_0_0j10
private theorem n6353_0_0j0 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t0
private theorem n6353_0_0j1 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t1
private theorem n6353_0_0j2 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t2
private theorem n6353_0_0j3 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t3
private theorem n6353_0_0j5 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t5
private theorem n6353_0_0j6 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6353_0_0v (fun _ => activeSpan130) n6353_0_0t6
private theorem n6353_0_0j7 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t7
private theorem n6353_0_0j8 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t8
private theorem n6353_0_0j9 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6353_0_0v (by simp) n6353_0_0t9
private theorem n6353_0_0j4 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6353_valid endpointValue6354_valid endpointPass6353_4
private theorem n6353_0_0j10 : SpanFeatureComponent (atomOwner ⟨6353,by decide⟩) 130 (⟨218625453,335544320,by decide,by decide⟩ : ℚ) (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6353_valid endpointValue6354_valid endpointPass6353_10
theorem atomReplay6353 : Numerics.SpanFeatureBounds (atomOwner ⟨6353,by decide⟩) (atomSpan ⟨6353,by decide⟩) (atomLeft ⟨6353,by decide⟩) (atomRight ⟨6353,by decide⟩) := by
  have hs : atomSpan ⟨6353,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6353,by decide⟩ = (⟨218625453,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6353,by decide⟩ = (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6353_0_0j0
  · exact n6353_0_0j1
  · exact n6353_0_0j2
  · exact n6353_0_0j3
  · exact n6353_0_0j4
  · exact n6353_0_0j5
  · exact n6353_0_0j6
  · exact n6353_0_0j7
  · exact n6353_0_0j8
  · exact n6353_0_0j9
  · exact n6353_0_0j10
private theorem n6354_0_0j0 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t0
private theorem n6354_0_0j1 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t1
private theorem n6354_0_0j2 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t2
private theorem n6354_0_0j3 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t3
private theorem n6354_0_0j5 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t5
private theorem n6354_0_0j6 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6354_0_0v (fun _ => activeSpan130) n6354_0_0t6
private theorem n6354_0_0j7 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t7
private theorem n6354_0_0j8 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t8
private theorem n6354_0_0j9 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6354_0_0v (by simp) n6354_0_0t9
private theorem n6354_0_0j4 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6354_valid endpointValue6355_valid endpointPass6354_4
private theorem n6354_0_0j10 : SpanFeatureComponent (atomOwner ⟨6354,by decide⟩) 130 (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6354_valid endpointValue6355_valid endpointPass6354_10
theorem atomReplay6354 : Numerics.SpanFeatureBounds (atomOwner ⟨6354,by decide⟩) (atomSpan ⟨6354,by decide⟩) (atomLeft ⟨6354,by decide⟩) (atomRight ⟨6354,by decide⟩) := by
  have hs : atomSpan ⟨6354,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6354,by decide⟩ = (⟨3689356177,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6354,by decide⟩ = (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6354_0_0j0
  · exact n6354_0_0j1
  · exact n6354_0_0j2
  · exact n6354_0_0j3
  · exact n6354_0_0j4
  · exact n6354_0_0j5
  · exact n6354_0_0j6
  · exact n6354_0_0j7
  · exact n6354_0_0j8
  · exact n6354_0_0j9
  · exact n6354_0_0j10
private theorem n6355_0_0j0 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t0
private theorem n6355_0_0j1 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t1
private theorem n6355_0_0j2 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t2
private theorem n6355_0_0j3 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t3
private theorem n6355_0_0j5 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t5
private theorem n6355_0_0j6 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6355_0_0v (fun _ => activeSpan130) n6355_0_0t6
private theorem n6355_0_0j7 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t7
private theorem n6355_0_0j8 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t8
private theorem n6355_0_0j9 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6355_0_0v (by simp) n6355_0_0t9
private theorem n6355_0_0j4 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6355_valid endpointValue6356_valid endpointPass6355_4
private theorem n6355_0_0j10 : SpanFeatureComponent (atomOwner ⟨6355,by decide⟩) 130 (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) (⟨33361,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6355_valid endpointValue6356_valid endpointPass6355_10
theorem atomReplay6355 : Numerics.SpanFeatureBounds (atomOwner ⟨6355,by decide⟩) (atomSpan ⟨6355,by decide⟩) (atomLeft ⟨6355,by decide⟩) (atomRight ⟨6355,by decide⟩) := by
  have hs : atomSpan ⟨6355,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6355,by decide⟩ = (⟨5903052653,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6355,by decide⟩ = (⟨33361,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6355_0_0j0
  · exact n6355_0_0j1
  · exact n6355_0_0j2
  · exact n6355_0_0j3
  · exact n6355_0_0j4
  · exact n6355_0_0j5
  · exact n6355_0_0j6
  · exact n6355_0_0j7
  · exact n6355_0_0j8
  · exact n6355_0_0j9
  · exact n6355_0_0j10
private theorem n6356_0_0j0 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t0
private theorem n6356_0_0j1 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t1
private theorem n6356_0_0j2 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t2
private theorem n6356_0_0j3 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t3
private theorem n6356_0_0j5 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t5
private theorem n6356_0_0j6 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6356_0_0v (fun _ => activeSpan130) n6356_0_0t6
private theorem n6356_0_0j7 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t7
private theorem n6356_0_0j8 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t8
private theorem n6356_0_0j9 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6356_0_0v (by simp) n6356_0_0t9
private theorem n6356_0_0j4 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6356_valid endpointValue6357_valid endpointPass6356_4
private theorem n6356_0_0j10 : SpanFeatureComponent (atomOwner ⟨6356,by decide⟩) 130 (⟨33361,51200,by decide,by decide⟩ : ℚ) (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6356_valid endpointValue6357_valid endpointPass6356_10
theorem atomReplay6356 : Numerics.SpanFeatureBounds (atomOwner ⟨6356,by decide⟩) (atomSpan ⟨6356,by decide⟩) (atomLeft ⟨6356,by decide⟩) (atomRight ⟨6356,by decide⟩) := by
  have hs : atomSpan ⟨6356,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6356,by decide⟩ = (⟨33361,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6356,by decide⟩ = (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6356_0_0j0
  · exact n6356_0_0j1
  · exact n6356_0_0j2
  · exact n6356_0_0j3
  · exact n6356_0_0j4
  · exact n6356_0_0j5
  · exact n6356_0_0j6
  · exact n6356_0_0j7
  · exact n6356_0_0j8
  · exact n6356_0_0j9
  · exact n6356_0_0j10
private theorem n6357_0_0j0 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t0
private theorem n6357_0_0j1 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t1
private theorem n6357_0_0j2 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t2
private theorem n6357_0_0j3 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t3
private theorem n6357_0_0j5 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t5
private theorem n6357_0_0j6 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6357_0_0v (fun _ => activeSpan130) n6357_0_0t6
private theorem n6357_0_0j7 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t7
private theorem n6357_0_0j8 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t8
private theorem n6357_0_0j9 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6357_0_0v (by simp) n6357_0_0t9
private theorem n6357_0_0j4 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6357_valid endpointValue6358_valid endpointPass6357_4
private theorem n6357_0_0j10 : SpanFeatureComponent (atomOwner ⟨6357,by decide⟩) 130 (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6357_valid endpointValue6358_valid endpointPass6357_10
theorem atomReplay6357 : Numerics.SpanFeatureBounds (atomOwner ⟨6357,by decide⟩) (atomSpan ⟨6357,by decide⟩) (atomLeft ⟨6357,by decide⟩) (atomRight ⟨6357,by decide⟩) := by
  have hs : atomSpan ⟨6357,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6357,by decide⟩ = (⟨29516092703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6357,by decide⟩ = (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6357_0_0j0
  · exact n6357_0_0j1
  · exact n6357_0_0j2
  · exact n6357_0_0j3
  · exact n6357_0_0j4
  · exact n6357_0_0j5
  · exact n6357_0_0j6
  · exact n6357_0_0j7
  · exact n6357_0_0j8
  · exact n6357_0_0j9
  · exact n6357_0_0j10
private theorem n6358_0_0j0 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t0
private theorem n6358_0_0j1 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t1
private theorem n6358_0_0j2 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t2
private theorem n6358_0_0j3 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t3
private theorem n6358_0_0j5 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t5
private theorem n6358_0_0j6 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6358_0_0v (fun _ => activeSpan130) n6358_0_0t6
private theorem n6358_0_0j7 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t7
private theorem n6358_0_0j8 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t8
private theorem n6358_0_0j9 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6358_0_0v (by simp) n6358_0_0t9
private theorem n6358_0_0j4 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6358_valid endpointValue6359_valid endpointPass6358_4
private theorem n6358_0_0j10 : SpanFeatureComponent (atomOwner ⟨6358,by decide⟩) 130 (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6358_valid endpointValue6359_valid endpointPass6358_10
theorem atomReplay6358 : Numerics.SpanFeatureBounds (atomOwner ⟨6358,by decide⟩) (atomSpan ⟨6358,by decide⟩) (atomLeft ⟨6358,by decide⟩) (atomRight ⟨6358,by decide⟩) := by
  have hs : atomSpan ⟨6358,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6358,by decide⟩ = (⟨737912707,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6358,by decide⟩ = (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6358_0_0j0
  · exact n6358_0_0j1
  · exact n6358_0_0j2
  · exact n6358_0_0j3
  · exact n6358_0_0j4
  · exact n6358_0_0j5
  · exact n6358_0_0j6
  · exact n6358_0_0j7
  · exact n6358_0_0j8
  · exact n6358_0_0j9
  · exact n6358_0_0j10
private theorem n6359_0_0j0 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t0
private theorem n6359_0_0j1 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t1
private theorem n6359_0_0j2 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t2
private theorem n6359_0_0j3 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t3
private theorem n6359_0_0j5 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t5
private theorem n6359_0_0j6 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6359_0_0v (fun _ => activeSpan130) n6359_0_0t6
private theorem n6359_0_0j7 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t7
private theorem n6359_0_0j8 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t8
private theorem n6359_0_0j9 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6359_0_0v (by simp) n6359_0_0t9
private theorem n6359_0_0j4 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6359_valid endpointValue6360_valid endpointPass6359_4
private theorem n6359_0_0j10 : SpanFeatureComponent (atomOwner ⟨6359,by decide⟩) 130 (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) (⟨92241691,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6359_valid endpointValue6360_valid endpointPass6359_10
theorem atomReplay6359 : Numerics.SpanFeatureBounds (atomOwner ⟨6359,by decide⟩) (atomSpan ⟨6359,by decide⟩) (atomLeft ⟨6359,by decide⟩) (atomRight ⟨6359,by decide⟩) := by
  have hs : atomSpan ⟨6359,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6359,by decide⟩ = (⟨1093219423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6359,by decide⟩ = (⟨92241691,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6359_0_0j0
  · exact n6359_0_0j1
  · exact n6359_0_0j2
  · exact n6359_0_0j3
  · exact n6359_0_0j4
  · exact n6359_0_0j5
  · exact n6359_0_0j6
  · exact n6359_0_0j7
  · exact n6359_0_0j8
  · exact n6359_0_0j9
  · exact n6359_0_0j10
private theorem n6360_0_0j0 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t0
private theorem n6360_0_0j1 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t1
private theorem n6360_0_0j2 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t2
private theorem n6360_0_0j3 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t3
private theorem n6360_0_0j5 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t5
private theorem n6360_0_0j6 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6360_0_0v (fun _ => activeSpan130) n6360_0_0t6
private theorem n6360_0_0j7 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t7
private theorem n6360_0_0j8 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t8
private theorem n6360_0_0j9 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6360_0_0v (by simp) n6360_0_0t9
private theorem n6360_0_0j4 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6360_valid endpointValue6361_valid endpointPass6360_4
private theorem n6360_0_0j10 : SpanFeatureComponent (atomOwner ⟨6360,by decide⟩) 130 (⟨92241691,141557760,by decide,by decide⟩ : ℚ) (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6360_valid endpointValue6361_valid endpointPass6360_10
theorem atomReplay6360 : Numerics.SpanFeatureBounds (atomOwner ⟨6360,by decide⟩) (atomSpan ⟨6360,by decide⟩) (atomLeft ⟨6360,by decide⟩) (atomRight ⟨6360,by decide⟩) := by
  have hs : atomSpan ⟨6360,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6360,by decide⟩ = (⟨92241691,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6360,by decide⟩ = (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6360_0_0j0
  · exact n6360_0_0j1
  · exact n6360_0_0j2
  · exact n6360_0_0j3
  · exact n6360_0_0j4
  · exact n6360_0_0j5
  · exact n6360_0_0j6
  · exact n6360_0_0j7
  · exact n6360_0_0j8
  · exact n6360_0_0j9
  · exact n6360_0_0j10
private theorem n6361_0_0j0 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t0
private theorem n6361_0_0j1 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t1
private theorem n6361_0_0j2 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t2
private theorem n6361_0_0j3 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t3
private theorem n6361_0_0j5 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t5
private theorem n6361_0_0j6 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6361_0_0v (fun _ => activeSpan130) n6361_0_0t6
private theorem n6361_0_0j7 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t7
private theorem n6361_0_0j8 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t8
private theorem n6361_0_0j9 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6361_0_0v (by simp) n6361_0_0t9
private theorem n6361_0_0j4 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6361_valid endpointValue6362_valid endpointPass6361_4
private theorem n6361_0_0j10 : SpanFeatureComponent (atomOwner ⟨6361,by decide⟩) 130 (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) (⟨136658223,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6361_valid endpointValue6362_valid endpointPass6361_10
theorem atomReplay6361 : Numerics.SpanFeatureBounds (atomOwner ⟨6361,by decide⟩) (atomSpan ⟨6361,by decide⟩) (atomLeft ⟨6361,by decide⟩) (atomRight ⟨6361,by decide⟩) := by
  have hs : atomSpan ⟨6361,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6361,by decide⟩ = (⟨29517758371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6361,by decide⟩ = (⟨136658223,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6361_0_0j0
  · exact n6361_0_0j1
  · exact n6361_0_0j2
  · exact n6361_0_0j3
  · exact n6361_0_0j4
  · exact n6361_0_0j5
  · exact n6361_0_0j6
  · exact n6361_0_0j7
  · exact n6361_0_0j8
  · exact n6361_0_0j9
  · exact n6361_0_0j10
private theorem n6362_0_0j0 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t0
private theorem n6362_0_0j1 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t1
private theorem n6362_0_0j2 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t2
private theorem n6362_0_0j3 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t3
private theorem n6362_0_0j5 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t5
private theorem n6362_0_0j6 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6362_0_0v (fun _ => activeSpan130) n6362_0_0t6
private theorem n6362_0_0j7 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t7
private theorem n6362_0_0j8 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t8
private theorem n6362_0_0j9 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6362_0_0v (by simp) n6362_0_0t9
private theorem n6362_0_0j4 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6362_valid endpointValue6363_valid endpointPass6362_4
private theorem n6362_0_0j10 : SpanFeatureComponent (atomOwner ⟨6362,by decide⟩) 130 (⟨136658223,209715200,by decide,by decide⟩ : ℚ) (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6362_valid endpointValue6363_valid endpointPass6362_10
theorem atomReplay6362 : Numerics.SpanFeatureBounds (atomOwner ⟨6362,by decide⟩) (atomSpan ⟨6362,by decide⟩) (atomLeft ⟨6362,by decide⟩) (atomRight ⟨6362,by decide⟩) := by
  have hs : atomSpan ⟨6362,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6362,by decide⟩ = (⟨136658223,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6362,by decide⟩ = (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6362_0_0j0
  · exact n6362_0_0j1
  · exact n6362_0_0j2
  · exact n6362_0_0j3
  · exact n6362_0_0j4
  · exact n6362_0_0j5
  · exact n6362_0_0j6
  · exact n6362_0_0j7
  · exact n6362_0_0j8
  · exact n6362_0_0j9
  · exact n6362_0_0j10
private theorem n6363_0_0j0 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t0
private theorem n6363_0_0j1 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t1
private theorem n6363_0_0j2 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t2
private theorem n6363_0_0j3 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t3
private theorem n6363_0_0j5 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t5
private theorem n6363_0_0j6 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6363_0_0v (fun _ => activeSpan130) n6363_0_0t6
private theorem n6363_0_0j7 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t7
private theorem n6363_0_0j8 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t8
private theorem n6363_0_0j9 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6363_0_0v (by simp) n6363_0_0t9
private theorem n6363_0_0j4 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6363_valid endpointValue6364_valid endpointPass6363_4
private theorem n6363_0_0j10 : SpanFeatureComponent (atomOwner ⟨6363,by decide⟩) 130 (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) (⟨57654323,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6363_valid endpointValue6364_valid endpointPass6363_10
theorem atomReplay6363 : Numerics.SpanFeatureBounds (atomOwner ⟨6363,by decide⟩) (atomSpan ⟨6363,by decide⟩) (atomLeft ⟨6363,by decide⟩) (atomRight ⟨6363,by decide⟩) := by
  have hs : atomSpan ⟨6363,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6363,by decide⟩ = (⟨5903718901,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6363,by decide⟩ = (⟨57654323,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6363_0_0j0
  · exact n6363_0_0j1
  · exact n6363_0_0j2
  · exact n6363_0_0j3
  · exact n6363_0_0j4
  · exact n6363_0_0j5
  · exact n6363_0_0j6
  · exact n6363_0_0j7
  · exact n6363_0_0j8
  · exact n6363_0_0j9
  · exact n6363_0_0j10
private theorem n6364_0_0j0 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t0
private theorem n6364_0_0j1 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t1
private theorem n6364_0_0j2 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t2
private theorem n6364_0_0j3 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t3
private theorem n6364_0_0j5 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t5
private theorem n6364_0_0j6 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6364_0_0v (fun _ => activeSpan130) n6364_0_0t6
private theorem n6364_0_0j7 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t7
private theorem n6364_0_0j8 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t8
private theorem n6364_0_0j9 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6364_0_0v (by simp) n6364_0_0t9
private theorem n6364_0_0j4 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6364_valid endpointValue6365_valid endpointPass6364_4
private theorem n6364_0_0j10 : SpanFeatureComponent (atomOwner ⟨6364,by decide⟩) 130 (⟨57654323,88473600,by decide,by decide⟩ : ℚ) (⟨43732493,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6364_valid endpointValue6365_valid endpointPass6364_10
theorem atomReplay6364 : Numerics.SpanFeatureBounds (atomOwner ⟨6364,by decide⟩) (atomSpan ⟨6364,by decide⟩) (atomLeft ⟨6364,by decide⟩) (atomRight ⟨6364,by decide⟩) := by
  have hs : atomSpan ⟨6364,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6364,by decide⟩ = (⟨57654323,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6364,by decide⟩ = (⟨43732493,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6364_0_0j0
  · exact n6364_0_0j1
  · exact n6364_0_0j2
  · exact n6364_0_0j3
  · exact n6364_0_0j4
  · exact n6364_0_0j5
  · exact n6364_0_0j6
  · exact n6364_0_0j7
  · exact n6364_0_0j8
  · exact n6364_0_0j9
  · exact n6364_0_0j10
private theorem n6365_0_0j0 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t0
private theorem n6365_0_0j1 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t1
private theorem n6365_0_0j2 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t2
private theorem n6365_0_0j3 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t3
private theorem n6365_0_0j5 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t5
private theorem n6365_0_0j6 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6365_0_0v (fun _ => activeSpan130) n6365_0_0t6
private theorem n6365_0_0j7 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t7
private theorem n6365_0_0j8 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t8
private theorem n6365_0_0j9 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6365_0_0v (by simp) n6365_0_0t9
private theorem n6365_0_0j4 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6365_valid endpointValue6366_valid endpointPass6365_4
private theorem n6365_0_0j10 : SpanFeatureComponent (atomOwner ⟨6365,by decide⟩) 130 (⟨43732493,67108864,by decide,by decide⟩ : ℚ) (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6365_valid endpointValue6366_valid endpointPass6365_10
theorem atomReplay6365 : Numerics.SpanFeatureBounds (atomOwner ⟨6365,by decide⟩) (atomSpan ⟨6365,by decide⟩) (atomLeft ⟨6365,by decide⟩) (atomRight ⟨6365,by decide⟩) := by
  have hs : atomSpan ⟨6365,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6365,by decide⟩ = (⟨43732493,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6365,by decide⟩ = (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6365_0_0j0
  · exact n6365_0_0j1
  · exact n6365_0_0j2
  · exact n6365_0_0j3
  · exact n6365_0_0j4
  · exact n6365_0_0j5
  · exact n6365_0_0j6
  · exact n6365_0_0j7
  · exact n6365_0_0j8
  · exact n6365_0_0j9
  · exact n6365_0_0j10
private theorem n6366_0_0j0 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t0
private theorem n6366_0_0j1 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t1
private theorem n6366_0_0j2 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t2
private theorem n6366_0_0j3 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t3
private theorem n6366_0_0j5 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t5
private theorem n6366_0_0j6 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6366_0_0v (fun _ => activeSpan130) n6366_0_0t6
private theorem n6366_0_0j7 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t7
private theorem n6366_0_0j8 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t8
private theorem n6366_0_0j9 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6366_0_0v (by simp) n6366_0_0t9
private theorem n6366_0_0j4 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6366_valid endpointValue6367_valid endpointPass6366_4
private theorem n6366_0_0j10 : SpanFeatureComponent (atomOwner ⟨6366,by decide⟩) 130 (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6366_valid endpointValue6367_valid endpointPass6366_10
theorem atomReplay6366 : Numerics.SpanFeatureBounds (atomOwner ⟨6366,by decide⟩) (atomSpan ⟨6366,by decide⟩) (atomLeft ⟨6366,by decide⟩) (atomRight ⟨6366,by decide⟩) := by
  have hs : atomSpan ⟨6366,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6366,by decide⟩ = (⟨3689981587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6366,by decide⟩ = (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6366_0_0j0
  · exact n6366_0_0j1
  · exact n6366_0_0j2
  · exact n6366_0_0j3
  · exact n6366_0_0j4
  · exact n6366_0_0j5
  · exact n6366_0_0j6
  · exact n6366_0_0j7
  · exact n6366_0_0j8
  · exact n6366_0_0j9
  · exact n6366_0_0j10
private theorem n6367_0_0j0 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t0
private theorem n6367_0_0j1 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t1
private theorem n6367_0_0j2 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t2
private theorem n6367_0_0j3 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t3
private theorem n6367_0_0j5 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t5
private theorem n6367_0_0j6 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6367_0_0v (fun _ => activeSpan130) n6367_0_0t6
private theorem n6367_0_0j7 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t7
private theorem n6367_0_0j8 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t8
private theorem n6367_0_0j9 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6367_0_0v (by simp) n6367_0_0t9
private theorem n6367_0_0j4 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6367_valid endpointValue6368_valid endpointPass6367_4
private theorem n6367_0_0j10 : SpanFeatureComponent (atomOwner ⟨6367,by decide⟩) 130 (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) (⟨3416747,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6367_valid endpointValue6368_valid endpointPass6367_10
theorem atomReplay6367 : Numerics.SpanFeatureBounds (atomOwner ⟨6367,by decide⟩) (atomSpan ⟨6367,by decide⟩) (atomLeft ⟨6367,by decide⟩) (atomRight ⟨6367,by decide⟩) := by
  have hs : atomSpan ⟨6367,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6367,by decide⟩ = (⟨29520273133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6367,by decide⟩ = (⟨3416747,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6367_0_0j0
  · exact n6367_0_0j1
  · exact n6367_0_0j2
  · exact n6367_0_0j3
  · exact n6367_0_0j4
  · exact n6367_0_0j5
  · exact n6367_0_0j6
  · exact n6367_0_0j7
  · exact n6367_0_0j8
  · exact n6367_0_0j9
  · exact n6367_0_0j10

theorem replayPart198 : CoversIndices AtomReplayed 6336 6368 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6336 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6336
  · intro h
    exact atomReplay6337
  · intro h
    exact atomReplay6338
  · intro h
    exact atomReplay6339
  · intro h
    exact atomReplay6340
  · intro h
    exact atomReplay6341
  · intro h
    exact atomReplay6342
  · intro h
    exact atomReplay6343
  · intro h
    exact atomReplay6344
  · intro h
    exact atomReplay6345
  · intro h
    exact atomReplay6346
  · intro h
    exact atomReplay6347
  · intro h
    exact atomReplay6348
  · intro h
    exact atomReplay6349
  · intro h
    exact atomReplay6350
  · intro h
    exact atomReplay6351
  · intro h
    exact atomReplay6352
  · intro h
    exact atomReplay6353
  · intro h
    exact atomReplay6354
  · intro h
    exact atomReplay6355
  · intro h
    exact atomReplay6356
  · intro h
    exact atomReplay6357
  · intro h
    exact atomReplay6358
  · intro h
    exact atomReplay6359
  · intro h
    exact atomReplay6360
  · intro h
    exact atomReplay6361
  · intro h
    exact atomReplay6362
  · intro h
    exact atomReplay6363
  · intro h
    exact atomReplay6364
  · intro h
    exact atomReplay6365
  · intro h
    exact atomReplay6366
  · intro h
    exact atomReplay6367
end Frankl.CertificateFeature
