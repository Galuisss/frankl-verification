import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part204
import Frankl.CertificateFeatureReplay.Part202
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6528_0_0j0 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t0
private theorem n6528_0_0j1 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t1
private theorem n6528_0_0j2 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t2
private theorem n6528_0_0j3 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t3
private theorem n6528_0_0j5 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t5
private theorem n6528_0_0j6 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6528_0_0v (fun _ => activeSpan130) n6528_0_0t6
private theorem n6528_0_0j7 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t7
private theorem n6528_0_0j8 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t8
private theorem n6528_0_0j9 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6528_0_0v (by simp) n6528_0_0t9
private theorem n6528_0_0j4 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6528_valid endpointValue6529_valid endpointPass6528_4
private theorem n6528_0_0j10 : SpanFeatureComponent (atomOwner ⟨6528,by decide⟩) 130 (⟨92470129,141557760,by decide,by decide⟩ : ℚ) (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6528_valid endpointValue6529_valid endpointPass6528_10
theorem atomReplay6528 : Numerics.SpanFeatureBounds (atomOwner ⟨6528,by decide⟩) (atomSpan ⟨6528,by decide⟩) (atomLeft ⟨6528,by decide⟩) (atomRight ⟨6528,by decide⟩) := by
  have hs : atomSpan ⟨6528,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6528,by decide⟩ = (⟨92470129,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6528,by decide⟩ = (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6528_0_0j0
  · exact n6528_0_0j1
  · exact n6528_0_0j2
  · exact n6528_0_0j3
  · exact n6528_0_0j4
  · exact n6528_0_0j5
  · exact n6528_0_0j6
  · exact n6528_0_0j7
  · exact n6528_0_0j8
  · exact n6528_0_0j9
  · exact n6528_0_0j10
private theorem n6529_0_0j0 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t0
private theorem n6529_0_0j1 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t1
private theorem n6529_0_0j2 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t2
private theorem n6529_0_0j3 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t3
private theorem n6529_0_0j5 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t5
private theorem n6529_0_0j6 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6529_0_0v (fun _ => activeSpan130) n6529_0_0t6
private theorem n6529_0_0j7 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t7
private theorem n6529_0_0j8 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t8
private theorem n6529_0_0j9 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6529_0_0v (by simp) n6529_0_0t9
private theorem n6529_0_0j4 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6529_valid endpointValue6530_valid endpointPass6529_4
private theorem n6529_0_0j10 : SpanFeatureComponent (atomOwner ⟨6529,by decide⟩) 130 (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) (⟨27399343,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6529_valid endpointValue6530_valid endpointPass6529_10
theorem atomReplay6529 : Numerics.SpanFeatureBounds (atomOwner ⟨6529,by decide⟩) (atomSpan ⟨6529,by decide⟩) (atomLeft ⟨6529,by decide⟩) (atomRight ⟨6529,by decide⟩) := by
  have hs : atomSpan ⟨6529,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6529,by decide⟩ = (⟨29590866091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6529,by decide⟩ = (⟨27399343,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6529_0_0j0
  · exact n6529_0_0j1
  · exact n6529_0_0j2
  · exact n6529_0_0j3
  · exact n6529_0_0j4
  · exact n6529_0_0j5
  · exact n6529_0_0j6
  · exact n6529_0_0j7
  · exact n6529_0_0j8
  · exact n6529_0_0j9
  · exact n6529_0_0j10
private theorem n6530_0_0j0 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t0
private theorem n6530_0_0j1 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t1
private theorem n6530_0_0j2 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t2
private theorem n6530_0_0j3 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t3
private theorem n6530_0_0j5 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t5
private theorem n6530_0_0j6 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6530_0_0v (fun _ => activeSpan130) n6530_0_0t6
private theorem n6530_0_0j7 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t7
private theorem n6530_0_0j8 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t8
private theorem n6530_0_0j9 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6530_0_0v (by simp) n6530_0_0t9
private theorem n6530_0_0j4 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6530_valid endpointValue6531_valid endpointPass6530_4
private theorem n6530_0_0j10 : SpanFeatureComponent (atomOwner ⟨6530,by decide⟩) 130 (⟨27399343,41943040,by decide,by decide⟩ : ℚ) (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6530_valid endpointValue6531_valid endpointPass6530_10
theorem atomReplay6530 : Numerics.SpanFeatureBounds (atomOwner ⟨6530,by decide⟩) (atomSpan ⟨6530,by decide⟩) (atomLeft ⟨6530,by decide⟩) (atomRight ⟨6530,by decide⟩) := by
  have hs : atomSpan ⟨6530,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6530,by decide⟩ = (⟨27399343,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6530,by decide⟩ = (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6530_0_0j0
  · exact n6530_0_0j1
  · exact n6530_0_0j2
  · exact n6530_0_0j3
  · exact n6530_0_0j4
  · exact n6530_0_0j5
  · exact n6530_0_0j6
  · exact n6530_0_0j7
  · exact n6530_0_0j8
  · exact n6530_0_0j9
  · exact n6530_0_0j10
private theorem n6531_0_0j0 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t0
private theorem n6531_0_0j1 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t1
private theorem n6531_0_0j2 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t2
private theorem n6531_0_0j3 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t3
private theorem n6531_0_0j5 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t5
private theorem n6531_0_0j6 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6531_0_0v (fun _ => activeSpan130) n6531_0_0t6
private theorem n6531_0_0j7 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t7
private theorem n6531_0_0j8 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t8
private theorem n6531_0_0j9 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6531_0_0v (by simp) n6531_0_0t9
private theorem n6531_0_0j4 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6531_valid endpointValue6532_valid endpointPass6531_4
private theorem n6531_0_0j10 : SpanFeatureComponent (atomOwner ⟨6531,by decide⟩) 130 (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) (⟨7224643,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6531_valid endpointValue6532_valid endpointPass6531_10
theorem atomReplay6531 : Numerics.SpanFeatureBounds (atomOwner ⟨6531,by decide⟩) (atomSpan ⟨6531,by decide⟩) (atomLeft ⟨6531,by decide⟩) (atomRight ⟨6531,by decide⟩) := by
  have hs : atomSpan ⟨6531,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6531,by decide⟩ = (⟨29591714321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6531,by decide⟩ = (⟨7224643,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6531_0_0j0
  · exact n6531_0_0j1
  · exact n6531_0_0j2
  · exact n6531_0_0j3
  · exact n6531_0_0j4
  · exact n6531_0_0j5
  · exact n6531_0_0j6
  · exact n6531_0_0j7
  · exact n6531_0_0j8
  · exact n6531_0_0j9
  · exact n6531_0_0j10
private theorem n6532_0_0j0 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t0
private theorem n6532_0_0j1 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t1
private theorem n6532_0_0j2 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t2
private theorem n6532_0_0j3 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t3
private theorem n6532_0_0j5 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t5
private theorem n6532_0_0j6 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6532_0_0v (fun _ => activeSpan130) n6532_0_0t6
private theorem n6532_0_0j7 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t7
private theorem n6532_0_0j8 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t8
private theorem n6532_0_0j9 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6532_0_0v (by simp) n6532_0_0t9
private theorem n6532_0_0j4 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6532_valid endpointValue6533_valid endpointPass6532_4
private theorem n6532_0_0j10 : SpanFeatureComponent (atomOwner ⟨6532,by decide⟩) 130 (⟨7224643,11059200,by decide,by decide⟩ : ℚ) (⟨219204153,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6532_valid endpointValue6533_valid endpointPass6532_10
theorem atomReplay6532 : Numerics.SpanFeatureBounds (atomOwner ⟨6532,by decide⟩) (atomSpan ⟨6532,by decide⟩) (atomLeft ⟨6532,by decide⟩) (atomRight ⟨6532,by decide⟩) := by
  have hs : atomSpan ⟨6532,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6532,by decide⟩ = (⟨7224643,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6532,by decide⟩ = (⟨219204153,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6532_0_0j0
  · exact n6532_0_0j1
  · exact n6532_0_0j2
  · exact n6532_0_0j3
  · exact n6532_0_0j4
  · exact n6532_0_0j5
  · exact n6532_0_0j6
  · exact n6532_0_0j7
  · exact n6532_0_0j8
  · exact n6532_0_0j9
  · exact n6532_0_0j10
private theorem n6533_0_0j0 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t0
private theorem n6533_0_0j1 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t1
private theorem n6533_0_0j2 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t2
private theorem n6533_0_0j3 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t3
private theorem n6533_0_0j5 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t5
private theorem n6533_0_0j6 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6533_0_0v (fun _ => activeSpan130) n6533_0_0t6
private theorem n6533_0_0j7 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t7
private theorem n6533_0_0j8 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t8
private theorem n6533_0_0j9 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6533_0_0v (by simp) n6533_0_0t9
private theorem n6533_0_0j4 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6533_valid endpointValue6534_valid endpointPass6533_4
private theorem n6533_0_0j10 : SpanFeatureComponent (atomOwner ⟨6533,by decide⟩) 130 (⟨219204153,335544320,by decide,by decide⟩ : ℚ) (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6533_valid endpointValue6534_valid endpointPass6533_10
theorem atomReplay6533 : Numerics.SpanFeatureBounds (atomOwner ⟨6533,by decide⟩) (atomSpan ⟨6533,by decide⟩) (atomLeft ⟨6533,by decide⟩) (atomRight ⟨6533,by decide⟩) := by
  have hs : atomSpan ⟨6533,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6533,by decide⟩ = (⟨219204153,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6533,by decide⟩ = (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6533_0_0j0
  · exact n6533_0_0j1
  · exact n6533_0_0j2
  · exact n6533_0_0j3
  · exact n6533_0_0j4
  · exact n6533_0_0j5
  · exact n6533_0_0j6
  · exact n6533_0_0j7
  · exact n6533_0_0j8
  · exact n6533_0_0j9
  · exact n6533_0_0j10
private theorem n6534_0_0j0 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t0
private theorem n6534_0_0j1 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t1
private theorem n6534_0_0j2 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t2
private theorem n6534_0_0j3 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t3
private theorem n6534_0_0j5 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t5
private theorem n6534_0_0j6 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6534_0_0v (fun _ => activeSpan130) n6534_0_0t6
private theorem n6534_0_0j7 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t7
private theorem n6534_0_0j8 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t8
private theorem n6534_0_0j9 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6534_0_0v (by simp) n6534_0_0t9
private theorem n6534_0_0j4 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6534_valid endpointValue6535_valid endpointPass6534_4
private theorem n6534_0_0j10 : SpanFeatureComponent (atomOwner ⟨6534,by decide⟩) 130 (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6534_valid endpointValue6535_valid endpointPass6534_10
theorem atomReplay6534 : Numerics.SpanFeatureBounds (atomOwner ⟨6534,by decide⟩) (atomSpan ⟨6534,by decide⟩) (atomLeft ⟨6534,by decide⟩) (atomRight ⟨6534,by decide⟩) := by
  have hs : atomSpan ⟨6534,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6534,by decide⟩ = (⟨3699122887,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6534,by decide⟩ = (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6534_0_0j0
  · exact n6534_0_0j1
  · exact n6534_0_0j2
  · exact n6534_0_0j3
  · exact n6534_0_0j4
  · exact n6534_0_0j5
  · exact n6534_0_0j6
  · exact n6534_0_0j7
  · exact n6534_0_0j8
  · exact n6534_0_0j9
  · exact n6534_0_0j10
private theorem n6535_0_0j0 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t0
private theorem n6535_0_0j1 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t1
private theorem n6535_0_0j2 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t2
private theorem n6535_0_0j3 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t3
private theorem n6535_0_0j5 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t5
private theorem n6535_0_0j6 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6535_0_0v (fun _ => activeSpan130) n6535_0_0t6
private theorem n6535_0_0j7 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t7
private theorem n6535_0_0j8 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t8
private theorem n6535_0_0j9 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6535_0_0v (by simp) n6535_0_0t9
private theorem n6535_0_0j4 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6535_valid endpointValue6536_valid endpointPass6535_4
private theorem n6535_0_0j10 : SpanFeatureComponent (atomOwner ⟨6535,by decide⟩) 130 (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) (⟨17126057,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6535_valid endpointValue6536_valid endpointPass6535_10
theorem atomReplay6535 : Numerics.SpanFeatureBounds (atomOwner ⟨6535,by decide⟩) (atomSpan ⟨6535,by decide⟩) (atomLeft ⟨6535,by decide⟩) (atomRight ⟨6535,by decide⟩) := by
  have hs : atomSpan ⟨6535,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6535,by decide⟩ = (⟨5918681009,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6535,by decide⟩ = (⟨17126057,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6535_0_0j0
  · exact n6535_0_0j1
  · exact n6535_0_0j2
  · exact n6535_0_0j3
  · exact n6535_0_0j4
  · exact n6535_0_0j5
  · exact n6535_0_0j6
  · exact n6535_0_0j7
  · exact n6535_0_0j8
  · exact n6535_0_0j9
  · exact n6535_0_0j10
private theorem n6536_0_0j0 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t0
private theorem n6536_0_0j1 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t1
private theorem n6536_0_0j2 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t2
private theorem n6536_0_0j3 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t3
private theorem n6536_0_0j5 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t5
private theorem n6536_0_0j6 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6536_0_0v (fun _ => activeSpan130) n6536_0_0t6
private theorem n6536_0_0j7 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t7
private theorem n6536_0_0j8 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t8
private theorem n6536_0_0j9 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6536_0_0v (by simp) n6536_0_0t9
private theorem n6536_0_0j4 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6536_valid endpointValue6537_valid endpointPass6536_4
private theorem n6536_0_0j10 : SpanFeatureComponent (atomOwner ⟨6536,by decide⟩) 130 (⟨17126057,26214400,by decide,by decide⟩ : ℚ) (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6536_valid endpointValue6537_valid endpointPass6536_10
theorem atomReplay6536 : Numerics.SpanFeatureBounds (atomOwner ⟨6536,by decide⟩) (atomSpan ⟨6536,by decide⟩) (atomLeft ⟨6536,by decide⟩) (atomRight ⟨6536,by decide⟩) := by
  have hs : atomSpan ⟨6536,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6536,by decide⟩ = (⟨17126057,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6536,by decide⟩ = (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6536_0_0j0
  · exact n6536_0_0j1
  · exact n6536_0_0j2
  · exact n6536_0_0j3
  · exact n6536_0_0j4
  · exact n6536_0_0j5
  · exact n6536_0_0j6
  · exact n6536_0_0j7
  · exact n6536_0_0j8
  · exact n6536_0_0j9
  · exact n6536_0_0j10
private theorem n6537_0_0j0 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t0
private theorem n6537_0_0j1 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t1
private theorem n6537_0_0j2 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t2
private theorem n6537_0_0j3 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t3
private theorem n6537_0_0j5 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t5
private theorem n6537_0_0j6 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6537_0_0v (fun _ => activeSpan130) n6537_0_0t6
private theorem n6537_0_0j7 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t7
private theorem n6537_0_0j8 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t8
private theorem n6537_0_0j9 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6537_0_0v (by simp) n6537_0_0t9
private theorem n6537_0_0j4 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6537_valid endpointValue6538_valid endpointPass6537_4
private theorem n6537_0_0j10 : SpanFeatureComponent (atomOwner ⟨6537,by decide⟩) 130 (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6537_valid endpointValue6538_valid endpointPass6537_10
theorem atomReplay6537 : Numerics.SpanFeatureBounds (atomOwner ⟨6537,by decide⟩) (atomSpan ⟨6537,by decide⟩) (atomLeft ⟨6537,by decide⟩) (atomRight ⟨6537,by decide⟩) := by
  have hs : atomSpan ⟨6537,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6537,by decide⟩ = (⟨29594247443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6537,by decide⟩ = (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6537_0_0j0
  · exact n6537_0_0j1
  · exact n6537_0_0j2
  · exact n6537_0_0j3
  · exact n6537_0_0j4
  · exact n6537_0_0j5
  · exact n6537_0_0j6
  · exact n6537_0_0j7
  · exact n6537_0_0j8
  · exact n6537_0_0j9
  · exact n6537_0_0j10
private theorem n6538_0_0j0 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t0
private theorem n6538_0_0j1 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t1
private theorem n6538_0_0j2 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t2
private theorem n6538_0_0j3 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t3
private theorem n6538_0_0j5 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t5
private theorem n6538_0_0j6 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6538_0_0v (fun _ => activeSpan130) n6538_0_0t6
private theorem n6538_0_0j7 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t7
private theorem n6538_0_0j8 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t8
private theorem n6538_0_0j9 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6538_0_0v (by simp) n6538_0_0t9
private theorem n6538_0_0j4 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6538_valid endpointValue6539_valid endpointPass6538_4
private theorem n6538_0_0j10 : SpanFeatureComponent (atomOwner ⟨6538,by decide⟩) 130 (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6538_valid endpointValue6539_valid endpointPass6538_10
theorem atomReplay6538 : Numerics.SpanFeatureBounds (atomOwner ⟨6538,by decide⟩) (atomSpan ⟨6538,by decide⟩) (atomLeft ⟨6538,by decide⟩) (atomRight ⟨6538,by decide⟩) := by
  have hs : atomSpan ⟨6538,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6538,by decide⟩ = (⟨739866697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6538,by decide⟩ = (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6538_0_0j0
  · exact n6538_0_0j1
  · exact n6538_0_0j2
  · exact n6538_0_0j3
  · exact n6538_0_0j4
  · exact n6538_0_0j5
  · exact n6538_0_0j6
  · exact n6538_0_0j7
  · exact n6538_0_0j8
  · exact n6538_0_0j9
  · exact n6538_0_0j10
private theorem n6539_0_0j0 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t0
private theorem n6539_0_0j1 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t1
private theorem n6539_0_0j2 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t2
private theorem n6539_0_0j3 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t3
private theorem n6539_0_0j5 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t5
private theorem n6539_0_0j6 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6539_0_0v (fun _ => activeSpan130) n6539_0_0t6
private theorem n6539_0_0j7 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t7
private theorem n6539_0_0j8 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t8
private theorem n6539_0_0j9 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6539_0_0v (by simp) n6539_0_0t9
private theorem n6539_0_0j4 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6539_valid endpointValue6540_valid endpointPass6539_4
private theorem n6539_0_0j10 : SpanFeatureComponent (atomOwner ⟨6539,by decide⟩) 130 (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) (⟨2312149,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6539_valid endpointValue6540_valid endpointPass6539_10
theorem atomReplay6539 : Numerics.SpanFeatureBounds (atomOwner ⟨6539,by decide⟩) (atomSpan ⟨6539,by decide⟩) (atomLeft ⟨6539,by decide⟩) (atomRight ⟨6539,by decide⟩) := by
  have hs : atomSpan ⟨6539,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6539,by decide⟩ = (⟨1096114363,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6539,by decide⟩ = (⟨2312149,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6539_0_0j0
  · exact n6539_0_0j1
  · exact n6539_0_0j2
  · exact n6539_0_0j3
  · exact n6539_0_0j4
  · exact n6539_0_0j5
  · exact n6539_0_0j6
  · exact n6539_0_0j7
  · exact n6539_0_0j8
  · exact n6539_0_0j9
  · exact n6539_0_0j10
private theorem n6540_0_0j0 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t0
private theorem n6540_0_0j1 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t1
private theorem n6540_0_0j2 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t2
private theorem n6540_0_0j3 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t3
private theorem n6540_0_0j5 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t5
private theorem n6540_0_0j6 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6540_0_0v (fun _ => activeSpan130) n6540_0_0t6
private theorem n6540_0_0j7 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t7
private theorem n6540_0_0j8 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t8
private theorem n6540_0_0j9 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6540_0_0v (by simp) n6540_0_0t9
private theorem n6540_0_0j4 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6540_valid endpointValue6541_valid endpointPass6540_4
private theorem n6540_0_0j10 : SpanFeatureComponent (atomOwner ⟨6540,by decide⟩) 130 (⟨2312149,3538944,by decide,by decide⟩ : ℚ) (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6540_valid endpointValue6541_valid endpointPass6540_10
theorem atomReplay6540 : Numerics.SpanFeatureBounds (atomOwner ⟨6540,by decide⟩) (atomSpan ⟨6540,by decide⟩) (atomLeft ⟨6540,by decide⟩) (atomRight ⟨6540,by decide⟩) := by
  have hs : atomSpan ⟨6540,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6540,by decide⟩ = (⟨2312149,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6540,by decide⟩ = (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6540_0_0j0
  · exact n6540_0_0j1
  · exact n6540_0_0j2
  · exact n6540_0_0j3
  · exact n6540_0_0j4
  · exact n6540_0_0j5
  · exact n6540_0_0j6
  · exact n6540_0_0j7
  · exact n6540_0_0j8
  · exact n6540_0_0j9
  · exact n6540_0_0j10
private theorem n6541_0_0j0 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t0
private theorem n6541_0_0j1 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t1
private theorem n6541_0_0j2 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t2
private theorem n6541_0_0j3 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t3
private theorem n6541_0_0j5 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t5
private theorem n6541_0_0j6 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6541_0_0v (fun _ => activeSpan130) n6541_0_0t6
private theorem n6541_0_0j7 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t7
private theorem n6541_0_0j8 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t8
private theorem n6541_0_0j9 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6541_0_0v (by simp) n6541_0_0t9
private theorem n6541_0_0j4 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6541_valid endpointValue6542_valid endpointPass6541_4
private theorem n6541_0_0j10 : SpanFeatureComponent (atomOwner ⟨6541,by decide⟩) 130 (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) (⟨137020113,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6541_valid endpointValue6542_valid endpointPass6541_10
theorem atomReplay6541 : Numerics.SpanFeatureBounds (atomOwner ⟨6541,by decide⟩) (atomSpan ⟨6541,by decide⟩) (atomLeft ⟨6541,by decide⟩) (atomRight ⟨6541,by decide⟩) := by
  have hs : atomSpan ⟨6541,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6541,by decide⟩ = (⟨29595926071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6541,by decide⟩ = (⟨137020113,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6541_0_0j0
  · exact n6541_0_0j1
  · exact n6541_0_0j2
  · exact n6541_0_0j3
  · exact n6541_0_0j4
  · exact n6541_0_0j5
  · exact n6541_0_0j6
  · exact n6541_0_0j7
  · exact n6541_0_0j8
  · exact n6541_0_0j9
  · exact n6541_0_0j10
private theorem n6542_0_0j0 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t0
private theorem n6542_0_0j1 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t1
private theorem n6542_0_0j2 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t2
private theorem n6542_0_0j3 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t3
private theorem n6542_0_0j5 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t5
private theorem n6542_0_0j6 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6542_0_0v (fun _ => activeSpan130) n6542_0_0t6
private theorem n6542_0_0j7 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t7
private theorem n6542_0_0j8 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t8
private theorem n6542_0_0j9 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6542_0_0v (by simp) n6542_0_0t9
private theorem n6542_0_0j4 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6542_valid endpointValue6543_valid endpointPass6542_4
private theorem n6542_0_0j10 : SpanFeatureComponent (atomOwner ⟨6542,by decide⟩) 130 (⟨137020113,209715200,by decide,by decide⟩ : ℚ) (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6542_valid endpointValue6543_valid endpointPass6542_10
theorem atomReplay6542 : Numerics.SpanFeatureBounds (atomOwner ⟨6542,by decide⟩) (atomSpan ⟨6542,by decide⟩) (atomLeft ⟨6542,by decide⟩) (atomRight ⟨6542,by decide⟩) := by
  have hs : atomSpan ⟨6542,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6542,by decide⟩ = (⟨137020113,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6542,by decide⟩ = (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6542_0_0j0
  · exact n6542_0_0j1
  · exact n6542_0_0j2
  · exact n6542_0_0j3
  · exact n6542_0_0j4
  · exact n6542_0_0j5
  · exact n6542_0_0j6
  · exact n6542_0_0j7
  · exact n6542_0_0j8
  · exact n6542_0_0j9
  · exact n6542_0_0j10
private theorem n6543_0_0j0 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t0
private theorem n6543_0_0j1 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t1
private theorem n6543_0_0j2 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t2
private theorem n6543_0_0j3 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t3
private theorem n6543_0_0j5 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t5
private theorem n6543_0_0j6 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6543_0_0v (fun _ => activeSpan130) n6543_0_0t6
private theorem n6543_0_0j7 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t7
private theorem n6543_0_0j8 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t8
private theorem n6543_0_0j9 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6543_0_0v (by simp) n6543_0_0t9
private theorem n6543_0_0j4 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6543_valid endpointValue6544_valid endpointPass6543_4
private theorem n6543_0_0j10 : SpanFeatureComponent (atomOwner ⟨6543,by decide⟩) 130 (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) (⟨462455929,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6543_valid endpointValue6544_valid endpointPass6543_10
theorem atomReplay6543 : Numerics.SpanFeatureBounds (atomOwner ⟨6543,by decide⟩) (atomSpan ⟨6543,by decide⟩) (atomLeft ⟨6543,by decide⟩) (atomRight ⟨6543,by decide⟩) := by
  have hs : atomSpan ⟨6543,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6543,by decide⟩ = (⟨5919352441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6543,by decide⟩ = (⟨462455929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6543_0_0j0
  · exact n6543_0_0j1
  · exact n6543_0_0j2
  · exact n6543_0_0j3
  · exact n6543_0_0j4
  · exact n6543_0_0j5
  · exact n6543_0_0j6
  · exact n6543_0_0j7
  · exact n6543_0_0j8
  · exact n6543_0_0j9
  · exact n6543_0_0j10
private theorem n6544_0_0j0 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t0
private theorem n6544_0_0j1 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t1
private theorem n6544_0_0j2 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t2
private theorem n6544_0_0j3 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t3
private theorem n6544_0_0j5 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t5
private theorem n6544_0_0j6 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6544_0_0v (fun _ => activeSpan130) n6544_0_0t6
private theorem n6544_0_0j7 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t7
private theorem n6544_0_0j8 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t8
private theorem n6544_0_0j9 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6544_0_0v (by simp) n6544_0_0t9
private theorem n6544_0_0j4 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6544_valid endpointValue6545_valid endpointPass6544_4
private theorem n6544_0_0j10 : SpanFeatureComponent (atomOwner ⟨6544,by decide⟩) 130 (⟨462455929,707788800,by decide,by decide⟩ : ℚ) (⟨219241453,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6544_valid endpointValue6545_valid endpointPass6544_10
theorem atomReplay6544 : Numerics.SpanFeatureBounds (atomOwner ⟨6544,by decide⟩) (atomSpan ⟨6544,by decide⟩) (atomLeft ⟨6544,by decide⟩) (atomRight ⟨6544,by decide⟩) := by
  have hs : atomSpan ⟨6544,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6544,by decide⟩ = (⟨462455929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6544,by decide⟩ = (⟨219241453,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6544_0_0j0
  · exact n6544_0_0j1
  · exact n6544_0_0j2
  · exact n6544_0_0j3
  · exact n6544_0_0j4
  · exact n6544_0_0j5
  · exact n6544_0_0j6
  · exact n6544_0_0j7
  · exact n6544_0_0j8
  · exact n6544_0_0j9
  · exact n6544_0_0j10
private theorem n6545_0_0j0 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t0
private theorem n6545_0_0j1 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t1
private theorem n6545_0_0j2 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t2
private theorem n6545_0_0j3 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t3
private theorem n6545_0_0j5 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t5
private theorem n6545_0_0j6 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6545_0_0v (fun _ => activeSpan130) n6545_0_0t6
private theorem n6545_0_0j7 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t7
private theorem n6545_0_0j8 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t8
private theorem n6545_0_0j9 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6545_0_0v (by simp) n6545_0_0t9
private theorem n6545_0_0j4 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6545_valid endpointValue6546_valid endpointPass6545_4
private theorem n6545_0_0j10 : SpanFeatureComponent (atomOwner ⟨6545,by decide⟩) 130 (⟨219241453,335544320,by decide,by decide⟩ : ℚ) (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6545_valid endpointValue6546_valid endpointPass6545_10
theorem atomReplay6545 : Numerics.SpanFeatureBounds (atomOwner ⟨6545,by decide⟩) (atomSpan ⟨6545,by decide⟩) (atomLeft ⟨6545,by decide⟩) (atomRight ⟨6545,by decide⟩) := by
  have hs : atomSpan ⟨6545,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6545,by decide⟩ = (⟨219241453,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6545,by decide⟩ = (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6545_0_0j0
  · exact n6545_0_0j1
  · exact n6545_0_0j2
  · exact n6545_0_0j3
  · exact n6545_0_0j4
  · exact n6545_0_0j5
  · exact n6545_0_0j6
  · exact n6545_0_0j7
  · exact n6545_0_0j8
  · exact n6545_0_0j9
  · exact n6545_0_0j10
private theorem n6546_0_0j0 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t0
private theorem n6546_0_0j1 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t1
private theorem n6546_0_0j2 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t2
private theorem n6546_0_0j3 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t3
private theorem n6546_0_0j5 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t5
private theorem n6546_0_0j6 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6546_0_0v (fun _ => activeSpan130) n6546_0_0t6
private theorem n6546_0_0j7 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t7
private theorem n6546_0_0j8 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t8
private theorem n6546_0_0j9 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6546_0_0v (by simp) n6546_0_0t9
private theorem n6546_0_0j4 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6546_valid endpointValue6547_valid endpointPass6546_4
private theorem n6546_0_0j10 : SpanFeatureComponent (atomOwner ⟨6546,by decide⟩) 130 (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6546_valid endpointValue6547_valid endpointPass6546_10
theorem atomReplay6546 : Numerics.SpanFeatureBounds (atomOwner ⟨6546,by decide⟩) (atomSpan ⟨6546,by decide⟩) (atomLeft ⟨6546,by decide⟩) (atomRight ⟨6546,by decide⟩) := by
  have hs : atomSpan ⟨6546,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6546,by decide⟩ = (⟨3699751537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6546,by decide⟩ = (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6546_0_0j0
  · exact n6546_0_0j1
  · exact n6546_0_0j2
  · exact n6546_0_0j3
  · exact n6546_0_0j4
  · exact n6546_0_0j5
  · exact n6546_0_0j6
  · exact n6546_0_0j7
  · exact n6546_0_0j8
  · exact n6546_0_0j9
  · exact n6546_0_0j10
private theorem n6547_0_0j0 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t0
private theorem n6547_0_0j1 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t1
private theorem n6547_0_0j2 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t2
private theorem n6547_0_0j3 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t3
private theorem n6547_0_0j5 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t5
private theorem n6547_0_0j6 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6547_0_0v (fun _ => activeSpan130) n6547_0_0t6
private theorem n6547_0_0j7 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t7
private theorem n6547_0_0j8 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t8
private theorem n6547_0_0j9 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6547_0_0v (by simp) n6547_0_0t9
private theorem n6547_0_0j4 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6547_valid endpointValue6548_valid endpointPass6547_4
private theorem n6547_0_0j10 : SpanFeatureComponent (atomOwner ⟨6547,by decide⟩) 130 (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) (⟨6691,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6547_valid endpointValue6548_valid endpointPass6547_10
theorem atomReplay6547 : Numerics.SpanFeatureBounds (atomOwner ⟨6547,by decide⟩) (atomSpan ⟨6547,by decide⟩) (atomLeft ⟨6547,by decide⟩) (atomRight ⟨6547,by decide⟩) := by
  have hs : atomSpan ⟨6547,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6547,by decide⟩ = (⟨29598427873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6547,by decide⟩ = (⟨6691,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6547_0_0j0
  · exact n6547_0_0j1
  · exact n6547_0_0j2
  · exact n6547_0_0j3
  · exact n6547_0_0j4
  · exact n6547_0_0j5
  · exact n6547_0_0j6
  · exact n6547_0_0j7
  · exact n6547_0_0j8
  · exact n6547_0_0j9
  · exact n6547_0_0j10
private theorem n6548_0_0j0 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t0
private theorem n6548_0_0j1 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t1
private theorem n6548_0_0j2 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t2
private theorem n6548_0_0j3 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t3
private theorem n6548_0_0j5 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t5
private theorem n6548_0_0j6 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6548_0_0v (fun _ => activeSpan130) n6548_0_0t6
private theorem n6548_0_0j7 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t7
private theorem n6548_0_0j8 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t8
private theorem n6548_0_0j9 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6548_0_0v (by simp) n6548_0_0t9
private theorem n6548_0_0j4 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6548_valid endpointValue6549_valid endpointPass6548_4
private theorem n6548_0_0j10 : SpanFeatureComponent (atomOwner ⟨6548,by decide⟩) 130 (⟨6691,10240,by decide,by decide⟩ : ℚ) (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6548_valid endpointValue6549_valid endpointPass6548_10
theorem atomReplay6548 : Numerics.SpanFeatureBounds (atomOwner ⟨6548,by decide⟩) (atomSpan ⟨6548,by decide⟩) (atomLeft ⟨6548,by decide⟩) (atomRight ⟨6548,by decide⟩) := by
  have hs : atomSpan ⟨6548,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6548,by decide⟩ = (⟨6691,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6548,by decide⟩ = (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6548_0_0j0
  · exact n6548_0_0j1
  · exact n6548_0_0j2
  · exact n6548_0_0j3
  · exact n6548_0_0j4
  · exact n6548_0_0j5
  · exact n6548_0_0j6
  · exact n6548_0_0j7
  · exact n6548_0_0j8
  · exact n6548_0_0j9
  · exact n6548_0_0j10
private theorem n6549_0_0j0 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t0
private theorem n6549_0_0j1 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t1
private theorem n6549_0_0j2 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t2
private theorem n6549_0_0j3 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t3
private theorem n6549_0_0j5 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t5
private theorem n6549_0_0j6 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6549_0_0v (fun _ => activeSpan130) n6549_0_0t6
private theorem n6549_0_0j7 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t7
private theorem n6549_0_0j8 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t8
private theorem n6549_0_0j9 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6549_0_0v (by simp) n6549_0_0t9
private theorem n6549_0_0j4 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6549_valid endpointValue6550_valid endpointPass6549_4
private theorem n6549_0_0j10 : SpanFeatureComponent (atomOwner ⟨6549,by decide⟩) 130 (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6549_valid endpointValue6550_valid endpointPass6549_10
theorem atomReplay6549 : Numerics.SpanFeatureBounds (atomOwner ⟨6549,by decide⟩) (atomSpan ⟨6549,by decide⟩) (atomLeft ⟨6549,by decide⟩) (atomRight ⟨6549,by decide⟩) := by
  have hs : atomSpan ⟨6549,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6549,by decide⟩ = (⟨29599257311,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6549,by decide⟩ = (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6549_0_0j0
  · exact n6549_0_0j1
  · exact n6549_0_0j2
  · exact n6549_0_0j3
  · exact n6549_0_0j4
  · exact n6549_0_0j5
  · exact n6549_0_0j6
  · exact n6549_0_0j7
  · exact n6549_0_0j8
  · exact n6549_0_0j9
  · exact n6549_0_0j10
private theorem n6550_0_0j0 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t0
private theorem n6550_0_0j1 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t1
private theorem n6550_0_0j2 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t2
private theorem n6550_0_0j3 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t3
private theorem n6550_0_0j5 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t5
private theorem n6550_0_0j6 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6550_0_0v (fun _ => activeSpan130) n6550_0_0t6
private theorem n6550_0_0j7 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t7
private theorem n6550_0_0j8 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t8
private theorem n6550_0_0j9 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6550_0_0v (by simp) n6550_0_0t9
private theorem n6550_0_0j4 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6550_valid endpointValue6551_valid endpointPass6550_4
private theorem n6550_0_0j10 : SpanFeatureComponent (atomOwner ⟨6550,by decide⟩) 130 (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6550_valid endpointValue6551_valid endpointPass6550_10
theorem atomReplay6550 : Numerics.SpanFeatureBounds (atomOwner ⟨6550,by decide⟩) (atomSpan ⟨6550,by decide⟩) (atomLeft ⟨6550,by decide⟩) (atomRight ⟨6550,by decide⟩) := by
  have hs : atomSpan ⟨6550,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6550,by decide⟩ = (⟨739991779,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6550,by decide⟩ = (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6550_0_0j0
  · exact n6550_0_0j1
  · exact n6550_0_0j2
  · exact n6550_0_0j3
  · exact n6550_0_0j4
  · exact n6550_0_0j5
  · exact n6550_0_0j6
  · exact n6550_0_0j7
  · exact n6550_0_0j8
  · exact n6550_0_0j9
  · exact n6550_0_0j10
private theorem n6551_0_0j0 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t0
private theorem n6551_0_0j1 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t1
private theorem n6551_0_0j2 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t2
private theorem n6551_0_0j3 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t3
private theorem n6551_0_0j5 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t5
private theorem n6551_0_0j6 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6551_0_0v (fun _ => activeSpan130) n6551_0_0t6
private theorem n6551_0_0j7 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t7
private theorem n6551_0_0j8 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t8
private theorem n6551_0_0j9 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6551_0_0v (by simp) n6551_0_0t9
private theorem n6551_0_0j4 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6551_valid endpointValue6552_valid endpointPass6551_4
private theorem n6551_0_0j10 : SpanFeatureComponent (atomOwner ⟨6551,by decide⟩) 130 (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) (⟨462507767,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6551_valid endpointValue6552_valid endpointPass6551_10
theorem atomReplay6551 : Numerics.SpanFeatureBounds (atomOwner ⟨6551,by decide⟩) (atomSpan ⟨6551,by decide⟩) (atomLeft ⟨6551,by decide⟩) (atomRight ⟨6551,by decide⟩) := by
  have hs : atomSpan ⟨6551,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6551,by decide⟩ = (⟨1096299423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6551,by decide⟩ = (⟨462507767,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6551_0_0j0
  · exact n6551_0_0j1
  · exact n6551_0_0j2
  · exact n6551_0_0j3
  · exact n6551_0_0j4
  · exact n6551_0_0j5
  · exact n6551_0_0j6
  · exact n6551_0_0j7
  · exact n6551_0_0j8
  · exact n6551_0_0j9
  · exact n6551_0_0j10
private theorem n6552_0_0j0 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t0
private theorem n6552_0_0j1 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t1
private theorem n6552_0_0j2 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t2
private theorem n6552_0_0j3 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t3
private theorem n6552_0_0j5 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t5
private theorem n6552_0_0j6 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6552_0_0v (fun _ => activeSpan130) n6552_0_0t6
private theorem n6552_0_0j7 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t7
private theorem n6552_0_0j8 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t8
private theorem n6552_0_0j9 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6552_0_0v (by simp) n6552_0_0t9
private theorem n6552_0_0j4 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6552_valid endpointValue6553_valid endpointPass6552_4
private theorem n6552_0_0j10 : SpanFeatureComponent (atomOwner ⟨6552,by decide⟩) 130 (⟨462507767,707788800,by decide,by decide⟩ : ℚ) (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6552_valid endpointValue6553_valid endpointPass6552_10
theorem atomReplay6552 : Numerics.SpanFeatureBounds (atomOwner ⟨6552,by decide⟩) (atomSpan ⟨6552,by decide⟩) (atomLeft ⟨6552,by decide⟩) (atomRight ⟨6552,by decide⟩) := by
  have hs : atomSpan ⟨6552,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6552,by decide⟩ = (⟨462507767,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6552,by decide⟩ = (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6552_0_0j0
  · exact n6552_0_0j1
  · exact n6552_0_0j2
  · exact n6552_0_0j3
  · exact n6552_0_0j4
  · exact n6552_0_0j5
  · exact n6552_0_0j6
  · exact n6552_0_0j7
  · exact n6552_0_0j8
  · exact n6552_0_0j9
  · exact n6552_0_0j10
private theorem n6553_0_0j0 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t0
private theorem n6553_0_0j1 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t1
private theorem n6553_0_0j2 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t2
private theorem n6553_0_0j3 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t3
private theorem n6553_0_0j5 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t5
private theorem n6553_0_0j6 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6553_0_0v (fun _ => activeSpan130) n6553_0_0t6
private theorem n6553_0_0j7 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t7
private theorem n6553_0_0j8 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t8
private theorem n6553_0_0j9 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6553_0_0v (by simp) n6553_0_0t9
private theorem n6553_0_0j4 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6553_valid endpointValue6554_valid endpointPass6553_4
private theorem n6553_0_0j10 : SpanFeatureComponent (atomOwner ⟨6553,by decide⟩) 130 (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) (⟨137043151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6553_valid endpointValue6554_valid endpointPass6553_10
theorem atomReplay6553 : Numerics.SpanFeatureBounds (atomOwner ⟨6553,by decide⟩) (atomSpan ⟨6553,by decide⟩) (atomLeft ⟨6553,by decide⟩) (atomRight ⟨6553,by decide⟩) := by
  have hs : atomSpan ⟨6553,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6553,by decide⟩ = (⟨5920181831,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6553,by decide⟩ = (⟨137043151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6553_0_0j0
  · exact n6553_0_0j1
  · exact n6553_0_0j2
  · exact n6553_0_0j3
  · exact n6553_0_0j4
  · exact n6553_0_0j5
  · exact n6553_0_0j6
  · exact n6553_0_0j7
  · exact n6553_0_0j8
  · exact n6553_0_0j9
  · exact n6553_0_0j10
private theorem n6554_0_0j0 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t0
private theorem n6554_0_0j1 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t1
private theorem n6554_0_0j2 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t2
private theorem n6554_0_0j3 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t3
private theorem n6554_0_0j5 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t5
private theorem n6554_0_0j6 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6554_0_0v (fun _ => activeSpan130) n6554_0_0t6
private theorem n6554_0_0j7 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t7
private theorem n6554_0_0j8 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t8
private theorem n6554_0_0j9 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6554_0_0v (by simp) n6554_0_0t9
private theorem n6554_0_0j4 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6554_valid endpointValue6555_valid endpointPass6554_4
private theorem n6554_0_0j10 : SpanFeatureComponent (atomOwner ⟨6554,by decide⟩) 130 (⟨137043151,209715200,by decide,by decide⟩ : ℚ) (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6554_valid endpointValue6555_valid endpointPass6554_10
theorem atomReplay6554 : Numerics.SpanFeatureBounds (atomOwner ⟨6554,by decide⟩) (atomSpan ⟨6554,by decide⟩) (atomLeft ⟨6554,by decide⟩) (atomRight ⟨6554,by decide⟩) := by
  have hs : atomSpan ⟨6554,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6554,by decide⟩ = (⟨137043151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6554,by decide⟩ = (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6554_0_0j0
  · exact n6554_0_0j1
  · exact n6554_0_0j2
  · exact n6554_0_0j3
  · exact n6554_0_0j4
  · exact n6554_0_0j5
  · exact n6554_0_0j6
  · exact n6554_0_0j7
  · exact n6554_0_0j8
  · exact n6554_0_0j9
  · exact n6554_0_0j10
private theorem n6555_0_0j0 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t0
private theorem n6555_0_0j1 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t1
private theorem n6555_0_0j2 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t2
private theorem n6555_0_0j3 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t3
private theorem n6555_0_0j5 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t5
private theorem n6555_0_0j6 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6555_0_0v (fun _ => activeSpan130) n6555_0_0t6
private theorem n6555_0_0j7 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t7
private theorem n6555_0_0j8 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t8
private theorem n6555_0_0j9 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6555_0_0v (by simp) n6555_0_0t9
private theorem n6555_0_0j4 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6555_valid endpointValue6556_valid endpointPass6555_4
private theorem n6555_0_0j10 : SpanFeatureComponent (atomOwner ⟨6555,by decide⟩) 130 (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) (⟨57816683,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6555_valid endpointValue6556_valid endpointPass6555_10
theorem atomReplay6555 : Numerics.SpanFeatureBounds (atomOwner ⟨6555,by decide⟩) (atomSpan ⟨6555,by decide⟩) (atomLeft ⟨6555,by decide⟩) (atomRight ⟨6555,by decide⟩) := by
  have hs : atomSpan ⟨6555,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6555,by decide⟩ = (⟨5920346293,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6555,by decide⟩ = (⟨57816683,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6555_0_0j0
  · exact n6555_0_0j1
  · exact n6555_0_0j2
  · exact n6555_0_0j3
  · exact n6555_0_0j4
  · exact n6555_0_0j5
  · exact n6555_0_0j6
  · exact n6555_0_0j7
  · exact n6555_0_0j8
  · exact n6555_0_0j9
  · exact n6555_0_0j10
private theorem n6556_0_0j0 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t0
private theorem n6556_0_0j1 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t1
private theorem n6556_0_0j2 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t2
private theorem n6556_0_0j3 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t3
private theorem n6556_0_0j5 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t5
private theorem n6556_0_0j6 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6556_0_0v (fun _ => activeSpan130) n6556_0_0t6
private theorem n6556_0_0j7 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t7
private theorem n6556_0_0j8 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t8
private theorem n6556_0_0j9 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6556_0_0v (by simp) n6556_0_0t9
private theorem n6556_0_0j4 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6556_valid endpointValue6557_valid endpointPass6556_4
private theorem n6556_0_0j10 : SpanFeatureComponent (atomOwner ⟨6556,by decide⟩) 130 (⟨57816683,88473600,by decide,by decide⟩ : ℚ) (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6556_valid endpointValue6557_valid endpointPass6556_10
theorem atomReplay6556 : Numerics.SpanFeatureBounds (atomOwner ⟨6556,by decide⟩) (atomSpan ⟨6556,by decide⟩) (atomLeft ⟨6556,by decide⟩) (atomRight ⟨6556,by decide⟩) := by
  have hs : atomSpan ⟨6556,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6556,by decide⟩ = (⟨57816683,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6556,by decide⟩ = (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6556_0_0j0
  · exact n6556_0_0j1
  · exact n6556_0_0j2
  · exact n6556_0_0j3
  · exact n6556_0_0j4
  · exact n6556_0_0j5
  · exact n6556_0_0j6
  · exact n6556_0_0j7
  · exact n6556_0_0j8
  · exact n6556_0_0j9
  · exact n6556_0_0j10
private theorem n6557_0_0j0 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t0
private theorem n6557_0_0j1 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t1
private theorem n6557_0_0j2 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t2
private theorem n6557_0_0j3 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t3
private theorem n6557_0_0j5 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t5
private theorem n6557_0_0j6 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6557_0_0v (fun _ => activeSpan130) n6557_0_0t6
private theorem n6557_0_0j7 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t7
private theorem n6557_0_0j8 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t8
private theorem n6557_0_0j9 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6557_0_0v (by simp) n6557_0_0t9
private theorem n6557_0_0j4 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6557_valid endpointValue6558_valid endpointPass6557_4
private theorem n6557_0_0j10 : SpanFeatureComponent (atomOwner ⟨6557,by decide⟩) 130 (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6557_valid endpointValue6558_valid endpointPass6557_10
theorem atomReplay6557 : Numerics.SpanFeatureBounds (atomOwner ⟨6557,by decide⟩) (atomSpan ⟨6557,by decide⟩) (atomLeft ⟨6557,by decide⟩) (atomRight ⟨6557,by decide⟩) := by
  have hs : atomSpan ⟨6557,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6557,by decide⟩ = (⟨1096390789,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6557,by decide⟩ = (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6557_0_0j0
  · exact n6557_0_0j1
  · exact n6557_0_0j2
  · exact n6557_0_0j3
  · exact n6557_0_0j4
  · exact n6557_0_0j5
  · exact n6557_0_0j6
  · exact n6557_0_0j7
  · exact n6557_0_0j8
  · exact n6557_0_0j9
  · exact n6557_0_0j10
private theorem n6558_0_0j0 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t0
private theorem n6558_0_0j1 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t1
private theorem n6558_0_0j2 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t2
private theorem n6558_0_0j3 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t3
private theorem n6558_0_0j5 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t5
private theorem n6558_0_0j6 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6558_0_0v (fun _ => activeSpan130) n6558_0_0t6
private theorem n6558_0_0j7 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t7
private theorem n6558_0_0j8 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t8
private theorem n6558_0_0j9 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6558_0_0v (by simp) n6558_0_0t9
private theorem n6558_0_0j4 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6558_valid endpointValue6559_valid endpointPass6558_4
private theorem n6558_0_0j10 : SpanFeatureComponent (atomOwner ⟨6558,by decide⟩) 130 (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6558_valid endpointValue6559_valid endpointPass6558_10
theorem atomReplay6558 : Numerics.SpanFeatureBounds (atomOwner ⟨6558,by decide⟩) (atomSpan ⟨6558,by decide⟩) (atomLeft ⟨6558,by decide⟩) (atomRight ⟨6558,by decide⟩) := by
  have hs : atomSpan ⟨6558,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6558,by decide⟩ = (⟨740074007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6558,by decide⟩ = (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6558_0_0j0
  · exact n6558_0_0j1
  · exact n6558_0_0j2
  · exact n6558_0_0j3
  · exact n6558_0_0j4
  · exact n6558_0_0j5
  · exact n6558_0_0j6
  · exact n6558_0_0j7
  · exact n6558_0_0j8
  · exact n6558_0_0j9
  · exact n6558_0_0j10
private theorem n6559_0_0j0 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t0
private theorem n6559_0_0j1 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t1
private theorem n6559_0_0j2 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t2
private theorem n6559_0_0j3 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t3
private theorem n6559_0_0j5 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t5
private theorem n6559_0_0j6 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6559_0_0v (fun _ => activeSpan130) n6559_0_0t6
private theorem n6559_0_0j7 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t7
private theorem n6559_0_0j8 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t8
private theorem n6559_0_0j9 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6559_0_0v (by simp) n6559_0_0t9
private theorem n6559_0_0j4 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6559_valid endpointValue6560_valid endpointPass6559_4
private theorem n6559_0_0j10 : SpanFeatureComponent (atomOwner ⟨6559,by decide⟩) 130 (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) (⟨3426363,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6559_valid endpointValue6560_valid endpointPass6559_10
theorem atomReplay6559 : Numerics.SpanFeatureBounds (atomOwner ⟨6559,by decide⟩) (atomSpan ⟨6559,by decide⟩) (atomLeft ⟨6559,by decide⟩) (atomRight ⟨6559,by decide⟩) := by
  have hs : atomSpan ⟨6559,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6559,by decide⟩ = (⟨29603368621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6559,by decide⟩ = (⟨3426363,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6559_0_0j0
  · exact n6559_0_0j1
  · exact n6559_0_0j2
  · exact n6559_0_0j3
  · exact n6559_0_0j4
  · exact n6559_0_0j5
  · exact n6559_0_0j6
  · exact n6559_0_0j7
  · exact n6559_0_0j8
  · exact n6559_0_0j9
  · exact n6559_0_0j10

theorem replayPart204 : CoversIndices AtomReplayed 6528 6560 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6528 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6528
  · intro h
    exact atomReplay6529
  · intro h
    exact atomReplay6530
  · intro h
    exact atomReplay6531
  · intro h
    exact atomReplay6532
  · intro h
    exact atomReplay6533
  · intro h
    exact atomReplay6534
  · intro h
    exact atomReplay6535
  · intro h
    exact atomReplay6536
  · intro h
    exact atomReplay6537
  · intro h
    exact atomReplay6538
  · intro h
    exact atomReplay6539
  · intro h
    exact atomReplay6540
  · intro h
    exact atomReplay6541
  · intro h
    exact atomReplay6542
  · intro h
    exact atomReplay6543
  · intro h
    exact atomReplay6544
  · intro h
    exact atomReplay6545
  · intro h
    exact atomReplay6546
  · intro h
    exact atomReplay6547
  · intro h
    exact atomReplay6548
  · intro h
    exact atomReplay6549
  · intro h
    exact atomReplay6550
  · intro h
    exact atomReplay6551
  · intro h
    exact atomReplay6552
  · intro h
    exact atomReplay6553
  · intro h
    exact atomReplay6554
  · intro h
    exact atomReplay6555
  · intro h
    exact atomReplay6556
  · intro h
    exact atomReplay6557
  · intro h
    exact atomReplay6558
  · intro h
    exact atomReplay6559
end Frankl.CertificateFeature
