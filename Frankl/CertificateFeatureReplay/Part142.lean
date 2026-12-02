import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part142
import Frankl.CertificateFeatureReplay.Part140
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4544_0_0j0 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t0
private theorem n4544_0_0j1 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t1
private theorem n4544_0_0j2 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t2
private theorem n4544_0_0j3 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t3
private theorem n4544_0_0j5 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t5
private theorem n4544_0_0j6 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4544_0_0v (fun _ => activeSpan127) n4544_0_0t6
private theorem n4544_0_0j7 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t7
private theorem n4544_0_0j8 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t8
private theorem n4544_0_0j9 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4544_0_0v (by simp) n4544_0_0t9
private theorem n4544_0_0j4 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4544_valid endpointValue4545_valid endpointPass4544_4
private theorem n4544_0_0j10 : SpanFeatureComponent (atomOwner ⟨4544,by decide⟩) 127 (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4544_valid endpointValue4545_valid endpointPass4544_10
theorem atomReplay4544 : Numerics.SpanFeatureBounds (atomOwner ⟨4544,by decide⟩) (atomSpan ⟨4544,by decide⟩) (atomLeft ⟨4544,by decide⟩) (atomRight ⟨4544,by decide⟩) := by
  have hs : atomSpan ⟨4544,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4544,by decide⟩ = (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4544,by decide⟩ = (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4544_0_0j0
  · exact n4544_0_0j1
  · exact n4544_0_0j2
  · exact n4544_0_0j3
  · exact n4544_0_0j4
  · exact n4544_0_0j5
  · exact n4544_0_0j6
  · exact n4544_0_0j7
  · exact n4544_0_0j8
  · exact n4544_0_0j9
  · exact n4544_0_0j10
private theorem n4545_0_0j0 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t0
private theorem n4545_0_0j1 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t1
private theorem n4545_0_0j2 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t2
private theorem n4545_0_0j3 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t3
private theorem n4545_0_0j5 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t5
private theorem n4545_0_0j6 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4545_0_0v (fun _ => activeSpan127) n4545_0_0t6
private theorem n4545_0_0j7 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t7
private theorem n4545_0_0j8 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t8
private theorem n4545_0_0j9 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4545_0_0v (by simp) n4545_0_0t9
private theorem n4545_0_0j4 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4545_valid endpointValue4546_valid endpointPass4545_4
private theorem n4545_0_0j10 : SpanFeatureComponent (atomOwner ⟨4545,by decide⟩) 127 (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) (⟨880849,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4545_valid endpointValue4546_valid endpointPass4545_10
theorem atomReplay4545 : Numerics.SpanFeatureBounds (atomOwner ⟨4545,by decide⟩) (atomSpan ⟨4545,by decide⟩) (atomLeft ⟨4545,by decide⟩) (atomRight ⟨4545,by decide⟩) := by
  have hs : atomSpan ⟨4545,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4545,by decide⟩ = (⟨1069008179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4545,by decide⟩ = (⟨880849,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4545_0_0j0
  · exact n4545_0_0j1
  · exact n4545_0_0j2
  · exact n4545_0_0j3
  · exact n4545_0_0j4
  · exact n4545_0_0j5
  · exact n4545_0_0j6
  · exact n4545_0_0j7
  · exact n4545_0_0j8
  · exact n4545_0_0j9
  · exact n4545_0_0j10
private theorem n4546_0_0j0 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t0
private theorem n4546_0_0j1 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t1
private theorem n4546_0_0j2 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t2
private theorem n4546_0_0j3 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t3
private theorem n4546_0_0j5 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t5
private theorem n4546_0_0j6 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4546_0_0v (fun _ => activeSpan127) n4546_0_0t6
private theorem n4546_0_0j7 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t7
private theorem n4546_0_0j8 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t8
private theorem n4546_0_0j9 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4546_0_0v (by simp) n4546_0_0t9
private theorem n4546_0_0j4 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4546_valid endpointValue4547_valid endpointPass4546_4
private theorem n4546_0_0j10 : SpanFeatureComponent (atomOwner ⟨4546,by decide⟩) 127 (⟨880849,1382400,by decide,by decide⟩ : ℚ) (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4546_valid endpointValue4547_valid endpointPass4546_10
theorem atomReplay4546 : Numerics.SpanFeatureBounds (atomOwner ⟨4546,by decide⟩) (atomSpan ⟨4546,by decide⟩) (atomLeft ⟨4546,by decide⟩) (atomRight ⟨4546,by decide⟩) := by
  have hs : atomSpan ⟨4546,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4546,by decide⟩ = (⟨880849,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4546,by decide⟩ = (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4546_0_0j0
  · exact n4546_0_0j1
  · exact n4546_0_0j2
  · exact n4546_0_0j3
  · exact n4546_0_0j4
  · exact n4546_0_0j5
  · exact n4546_0_0j6
  · exact n4546_0_0j7
  · exact n4546_0_0j8
  · exact n4546_0_0j9
  · exact n4546_0_0j10
private theorem n4547_0_0j0 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t0
private theorem n4547_0_0j1 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t1
private theorem n4547_0_0j2 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t2
private theorem n4547_0_0j3 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t3
private theorem n4547_0_0j5 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t5
private theorem n4547_0_0j6 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4547_0_0v (fun _ => activeSpan127) n4547_0_0t6
private theorem n4547_0_0j7 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t7
private theorem n4547_0_0j8 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t8
private theorem n4547_0_0j9 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4547_0_0v (by simp) n4547_0_0t9
private theorem n4547_0_0j4 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4547_valid endpointValue4548_valid endpointPass4547_4
private theorem n4547_0_0j10 : SpanFeatureComponent (atomOwner ⟨4547,by decide⟩) 127 (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) (⟨5345285,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4547_valid endpointValue4548_valid endpointPass4547_10
theorem atomReplay4547 : Numerics.SpanFeatureBounds (atomOwner ⟨4547,by decide⟩) (atomSpan ⟨4547,by decide⟩) (atomLeft ⟨4547,by decide⟩) (atomRight ⟨4547,by decide⟩) := by
  have hs : atomSpan ⟨4547,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4547,by decide⟩ = (⟨28864099423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4547,by decide⟩ = (⟨5345285,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4547_0_0j0
  · exact n4547_0_0j1
  · exact n4547_0_0j2
  · exact n4547_0_0j3
  · exact n4547_0_0j4
  · exact n4547_0_0j5
  · exact n4547_0_0j6
  · exact n4547_0_0j7
  · exact n4547_0_0j8
  · exact n4547_0_0j9
  · exact n4547_0_0j10
private theorem n4548_0_0j0 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t0
private theorem n4548_0_0j1 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t1
private theorem n4548_0_0j2 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t2
private theorem n4548_0_0j3 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t3
private theorem n4548_0_0j5 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t5
private theorem n4548_0_0j6 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4548_0_0v (fun _ => activeSpan127) n4548_0_0t6
private theorem n4548_0_0j7 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t7
private theorem n4548_0_0j8 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t8
private theorem n4548_0_0j9 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4548_0_0v (by simp) n4548_0_0t9
private theorem n4548_0_0j4 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4548_valid endpointValue4549_valid endpointPass4548_4
private theorem n4548_0_0j10 : SpanFeatureComponent (atomOwner ⟨4548,by decide⟩) 127 (⟨5345285,8388608,by decide,by decide⟩ : ℚ) (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4548_valid endpointValue4549_valid endpointPass4548_10
theorem atomReplay4548 : Numerics.SpanFeatureBounds (atomOwner ⟨4548,by decide⟩) (atomSpan ⟨4548,by decide⟩) (atomLeft ⟨4548,by decide⟩) (atomRight ⟨4548,by decide⟩) := by
  have hs : atomSpan ⟨4548,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4548,by decide⟩ = (⟨5345285,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4548,by decide⟩ = (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4548_0_0j0
  · exact n4548_0_0j1
  · exact n4548_0_0j2
  · exact n4548_0_0j3
  · exact n4548_0_0j4
  · exact n4548_0_0j5
  · exact n4548_0_0j6
  · exact n4548_0_0j7
  · exact n4548_0_0j8
  · exact n4548_0_0j9
  · exact n4548_0_0j10
private theorem n4549_0_0j0 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t0
private theorem n4549_0_0j1 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t1
private theorem n4549_0_0j2 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t2
private theorem n4549_0_0j3 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t3
private theorem n4549_0_0j5 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t5
private theorem n4549_0_0j6 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4549_0_0v (fun _ => activeSpan127) n4549_0_0t6
private theorem n4549_0_0j7 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t7
private theorem n4549_0_0j8 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t8
private theorem n4549_0_0j9 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4549_0_0v (by simp) n4549_0_0t9
private theorem n4549_0_0j4 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4549_valid endpointValue4550_valid endpointPass4549_4
private theorem n4549_0_0j10 : SpanFeatureComponent (atomOwner ⟨4549,by decide⟩) 127 (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) (⟨451022167,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4549_valid endpointValue4550_valid endpointPass4549_10
theorem atomReplay4549 : Numerics.SpanFeatureBounds (atomOwner ⟨4549,by decide⟩) (atomSpan ⟨4549,by decide⟩) (atomLeft ⟨4549,by decide⟩) (atomRight ⟨4549,by decide⟩) := by
  have hs : atomSpan ⟨4549,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4549,by decide⟩ = (⟨28864978757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4549,by decide⟩ = (⟨451022167,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4549_0_0j0
  · exact n4549_0_0j1
  · exact n4549_0_0j2
  · exact n4549_0_0j3
  · exact n4549_0_0j4
  · exact n4549_0_0j5
  · exact n4549_0_0j6
  · exact n4549_0_0j7
  · exact n4549_0_0j8
  · exact n4549_0_0j9
  · exact n4549_0_0j10
private theorem n4550_0_0j0 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t0
private theorem n4550_0_0j1 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t1
private theorem n4550_0_0j2 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t2
private theorem n4550_0_0j3 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t3
private theorem n4550_0_0j5 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t5
private theorem n4550_0_0j6 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4550_0_0v (fun _ => activeSpan127) n4550_0_0t6
private theorem n4550_0_0j7 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t7
private theorem n4550_0_0j8 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t8
private theorem n4550_0_0j9 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4550_0_0v (by simp) n4550_0_0t9
private theorem n4550_0_0j4 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4550_valid endpointValue4551_valid endpointPass4550_4
private theorem n4550_0_0j10 : SpanFeatureComponent (atomOwner ⟨4550,by decide⟩) 127 (⟨451022167,707788800,by decide,by decide⟩ : ℚ) (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4550_valid endpointValue4551_valid endpointPass4550_10
theorem atomReplay4550 : Numerics.SpanFeatureBounds (atomOwner ⟨4550,by decide⟩) (atomSpan ⟨4550,by decide⟩) (atomLeft ⟨4550,by decide⟩) (atomRight ⟨4550,by decide⟩) := by
  have hs : atomSpan ⟨4550,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4550,by decide⟩ = (⟨451022167,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4550,by decide⟩ = (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4550_0_0j0
  · exact n4550_0_0j1
  · exact n4550_0_0j2
  · exact n4550_0_0j3
  · exact n4550_0_0j4
  · exact n4550_0_0j5
  · exact n4550_0_0j6
  · exact n4550_0_0j7
  · exact n4550_0_0j8
  · exact n4550_0_0j9
  · exact n4550_0_0j10
private theorem n4551_0_0j0 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t0
private theorem n4551_0_0j1 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t1
private theorem n4551_0_0j2 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t2
private theorem n4551_0_0j3 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t3
private theorem n4551_0_0j5 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t5
private theorem n4551_0_0j6 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4551_0_0v (fun _ => activeSpan127) n4551_0_0t6
private theorem n4551_0_0j7 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t7
private theorem n4551_0_0j8 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t8
private theorem n4551_0_0j9 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4551_0_0v (by simp) n4551_0_0t9
private theorem n4551_0_0j4 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4551_valid endpointValue4552_valid endpointPass4551_4
private theorem n4551_0_0j10 : SpanFeatureComponent (atomOwner ⟨4551,by decide⟩) 127 (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4551_valid endpointValue4552_valid endpointPass4551_10
theorem atomReplay4551 : Numerics.SpanFeatureBounds (atomOwner ⟨4551,by decide⟩) (atomSpan ⟨4551,by decide⟩) (atomLeft ⟨4551,by decide⟩) (atomRight ⟨4551,by decide⟩) := by
  have hs : atomSpan ⟨4551,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4551,by decide⟩ = (⟨1069105881,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4551,by decide⟩ = (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4551_0_0j0
  · exact n4551_0_0j1
  · exact n4551_0_0j2
  · exact n4551_0_0j3
  · exact n4551_0_0j4
  · exact n4551_0_0j5
  · exact n4551_0_0j6
  · exact n4551_0_0j7
  · exact n4551_0_0j8
  · exact n4551_0_0j9
  · exact n4551_0_0j10
private theorem n4552_0_0j0 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t0
private theorem n4552_0_0j1 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t1
private theorem n4552_0_0j2 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t2
private theorem n4552_0_0j3 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t3
private theorem n4552_0_0j5 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t5
private theorem n4552_0_0j6 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4552_0_0v (fun _ => activeSpan127) n4552_0_0t6
private theorem n4552_0_0j7 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t7
private theorem n4552_0_0j8 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t8
private theorem n4552_0_0j9 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4552_0_0v (by simp) n4552_0_0t9
private theorem n4552_0_0j4 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4552_valid endpointValue4553_valid endpointPass4552_4
private theorem n4552_0_0j10 : SpanFeatureComponent (atomOwner ⟨4552,by decide⟩) 127 (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4552_valid endpointValue4553_valid endpointPass4552_10
theorem atomReplay4552 : Numerics.SpanFeatureBounds (atomOwner ⟨4552,by decide⟩) (atomSpan ⟨4552,by decide⟩) (atomLeft ⟨4552,by decide⟩) (atomRight ⟨4552,by decide⟩) := by
  have hs : atomSpan ⟨4552,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4552,by decide⟩ = (⟨3608287381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4552,by decide⟩ = (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4552_0_0j0
  · exact n4552_0_0j1
  · exact n4552_0_0j2
  · exact n4552_0_0j3
  · exact n4552_0_0j4
  · exact n4552_0_0j5
  · exact n4552_0_0j6
  · exact n4552_0_0j7
  · exact n4552_0_0j8
  · exact n4552_0_0j9
  · exact n4552_0_0j10
private theorem n4553_0_0j0 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t0
private theorem n4553_0_0j1 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t1
private theorem n4553_0_0j2 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t2
private theorem n4553_0_0j3 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t3
private theorem n4553_0_0j5 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t5
private theorem n4553_0_0j6 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4553_0_0v (fun _ => activeSpan127) n4553_0_0t6
private theorem n4553_0_0j7 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t7
private theorem n4553_0_0j8 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t8
private theorem n4553_0_0j9 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4553_0_0v (by simp) n4553_0_0t9
private theorem n4553_0_0j4 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4553_valid endpointValue4554_valid endpointPass4553_4
private theorem n4553_0_0j10 : SpanFeatureComponent (atomOwner ⟨4553,by decide⟩) 127 (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) (⟨2088193,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4553_valid endpointValue4554_valid endpointPass4553_10
theorem atomReplay4553 : Numerics.SpanFeatureBounds (atomOwner ⟨4553,by decide⟩) (atomSpan ⟨4553,by decide⟩) (atomLeft ⟨4553,by decide⟩) (atomRight ⟨4553,by decide⟩) := by
  have hs : atomSpan ⟨4553,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4553,by decide⟩ = (⟨5773347893,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4553,by decide⟩ = (⟨2088193,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4553_0_0j0
  · exact n4553_0_0j1
  · exact n4553_0_0j2
  · exact n4553_0_0j3
  · exact n4553_0_0j4
  · exact n4553_0_0j5
  · exact n4553_0_0j6
  · exact n4553_0_0j7
  · exact n4553_0_0j8
  · exact n4553_0_0j9
  · exact n4553_0_0j10
private theorem n4554_0_0j0 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t0
private theorem n4554_0_0j1 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t1
private theorem n4554_0_0j2 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t2
private theorem n4554_0_0j3 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t3
private theorem n4554_0_0j5 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t5
private theorem n4554_0_0j6 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4554_0_0v (fun _ => activeSpan127) n4554_0_0t6
private theorem n4554_0_0j7 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t7
private theorem n4554_0_0j8 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t8
private theorem n4554_0_0j9 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4554_0_0v (by simp) n4554_0_0t9
private theorem n4554_0_0j4 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4554_valid endpointValue4555_valid endpointPass4554_4
private theorem n4554_0_0j10 : SpanFeatureComponent (atomOwner ⟨4554,by decide⟩) 127 (⟨2088193,3276800,by decide,by decide⟩ : ℚ) (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4554_valid endpointValue4555_valid endpointPass4554_10
theorem atomReplay4554 : Numerics.SpanFeatureBounds (atomOwner ⟨4554,by decide⟩) (atomSpan ⟨4554,by decide⟩) (atomLeft ⟨4554,by decide⟩) (atomRight ⟨4554,by decide⟩) := by
  have hs : atomSpan ⟨4554,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4554,by decide⟩ = (⟨2088193,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4554,by decide⟩ = (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4554_0_0j0
  · exact n4554_0_0j1
  · exact n4554_0_0j2
  · exact n4554_0_0j3
  · exact n4554_0_0j4
  · exact n4554_0_0j5
  · exact n4554_0_0j6
  · exact n4554_0_0j7
  · exact n4554_0_0j8
  · exact n4554_0_0j9
  · exact n4554_0_0j10
private theorem n4555_0_0j0 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t0
private theorem n4555_0_0j1 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t1
private theorem n4555_0_0j2 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t2
private theorem n4555_0_0j3 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t3
private theorem n4555_0_0j5 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t5
private theorem n4555_0_0j6 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4555_0_0v (fun _ => activeSpan127) n4555_0_0t6
private theorem n4555_0_0j7 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t7
private theorem n4555_0_0j8 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t8
private theorem n4555_0_0j9 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4555_0_0v (by simp) n4555_0_0t9
private theorem n4555_0_0j4 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4555_valid endpointValue4556_valid endpointPass4555_4
private theorem n4555_0_0j10 : SpanFeatureComponent (atomOwner ⟨4555,by decide⟩) 127 (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4555_valid endpointValue4556_valid endpointPass4555_10
theorem atomReplay4555 : Numerics.SpanFeatureBounds (atomOwner ⟨4555,by decide⟩) (atomSpan ⟨4555,by decide⟩) (atomLeft ⟨4555,by decide⟩) (atomRight ⟨4555,by decide⟩) := by
  have hs : atomSpan ⟨4555,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4555,by decide⟩ = (⟨28867620743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4555,by decide⟩ = (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4555_0_0j0
  · exact n4555_0_0j1
  · exact n4555_0_0j2
  · exact n4555_0_0j3
  · exact n4555_0_0j4
  · exact n4555_0_0j5
  · exact n4555_0_0j6
  · exact n4555_0_0j7
  · exact n4555_0_0j8
  · exact n4555_0_0j9
  · exact n4555_0_0j10
private theorem n4556_0_0j0 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t0
private theorem n4556_0_0j1 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t1
private theorem n4556_0_0j2 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t2
private theorem n4556_0_0j3 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t3
private theorem n4556_0_0j5 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t5
private theorem n4556_0_0j6 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4556_0_0v (fun _ => activeSpan127) n4556_0_0t6
private theorem n4556_0_0j7 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t7
private theorem n4556_0_0j8 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t8
private theorem n4556_0_0j9 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4556_0_0v (by simp) n4556_0_0t9
private theorem n4556_0_0j4 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4556_valid endpointValue4557_valid endpointPass4556_4
private theorem n4556_0_0j10 : SpanFeatureComponent (atomOwner ⟨4556,by decide⟩) 127 (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4556_valid endpointValue4557_valid endpointPass4556_10
theorem atomReplay4556 : Numerics.SpanFeatureBounds (atomOwner ⟨4556,by decide⟩) (atomSpan ⟨4556,by decide⟩) (atomLeft ⟨4556,by decide⟩) (atomRight ⟨4556,by decide⟩) := by
  have hs : atomSpan ⟨4556,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4556,by decide⟩ = (⟨3608507699,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4556,by decide⟩ = (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4556_0_0j0
  · exact n4556_0_0j1
  · exact n4556_0_0j2
  · exact n4556_0_0j3
  · exact n4556_0_0j4
  · exact n4556_0_0j5
  · exact n4556_0_0j6
  · exact n4556_0_0j7
  · exact n4556_0_0j8
  · exact n4556_0_0j9
  · exact n4556_0_0j10
private theorem n4557_0_0j0 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t0
private theorem n4557_0_0j1 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t1
private theorem n4557_0_0j2 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t2
private theorem n4557_0_0j3 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t3
private theorem n4557_0_0j5 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t5
private theorem n4557_0_0j6 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4557_0_0v (fun _ => activeSpan127) n4557_0_0t6
private theorem n4557_0_0j7 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t7
private theorem n4557_0_0j8 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t8
private theorem n4557_0_0j9 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4557_0_0v (by simp) n4557_0_0t9
private theorem n4557_0_0j4 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4557_valid endpointValue4558_valid endpointPass4557_4
private theorem n4557_0_0j10 : SpanFeatureComponent (atomOwner ⟨4557,by decide⟩) 127 (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) (⟨90215449,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4557_valid endpointValue4558_valid endpointPass4557_10
theorem atomReplay4557 : Numerics.SpanFeatureBounds (atomOwner ⟨4557,by decide⟩) (atomSpan ⟨4557,by decide⟩) (atomLeft ⟨4557,by decide⟩) (atomRight ⟨4557,by decide⟩) := by
  have hs : atomSpan ⟨4557,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4557,by decide⟩ = (⟨1069203799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4557,by decide⟩ = (⟨90215449,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4557_0_0j0
  · exact n4557_0_0j1
  · exact n4557_0_0j2
  · exact n4557_0_0j3
  · exact n4557_0_0j4
  · exact n4557_0_0j5
  · exact n4557_0_0j6
  · exact n4557_0_0j7
  · exact n4557_0_0j8
  · exact n4557_0_0j9
  · exact n4557_0_0j10
private theorem n4558_0_0j0 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t0
private theorem n4558_0_0j1 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t1
private theorem n4558_0_0j2 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t2
private theorem n4558_0_0j3 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t3
private theorem n4558_0_0j5 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t5
private theorem n4558_0_0j6 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4558_0_0v (fun _ => activeSpan127) n4558_0_0t6
private theorem n4558_0_0j7 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t7
private theorem n4558_0_0j8 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t8
private theorem n4558_0_0j9 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4558_0_0v (by simp) n4558_0_0t9
private theorem n4558_0_0j4 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4558_valid endpointValue4559_valid endpointPass4558_4
private theorem n4558_0_0j10 : SpanFeatureComponent (atomOwner ⟨4558,by decide⟩) 127 (⟨90215449,141557760,by decide,by decide⟩ : ℚ) (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4558_valid endpointValue4559_valid endpointPass4558_10
theorem atomReplay4558 : Numerics.SpanFeatureBounds (atomOwner ⟨4558,by decide⟩) (atomSpan ⟨4558,by decide⟩) (atomLeft ⟨4558,by decide⟩) (atomRight ⟨4558,by decide⟩) := by
  have hs : atomSpan ⟨4558,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4558,by decide⟩ = (⟨90215449,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4558,by decide⟩ = (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4558_0_0j0
  · exact n4558_0_0j1
  · exact n4558_0_0j2
  · exact n4558_0_0j3
  · exact n4558_0_0j4
  · exact n4558_0_0j5
  · exact n4558_0_0j6
  · exact n4558_0_0j7
  · exact n4558_0_0j8
  · exact n4558_0_0j9
  · exact n4558_0_0j10
private theorem n4559_0_0j0 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t0
private theorem n4559_0_0j1 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t1
private theorem n4559_0_0j2 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t2
private theorem n4559_0_0j3 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t3
private theorem n4559_0_0j5 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t5
private theorem n4559_0_0j6 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4559_0_0v (fun _ => activeSpan127) n4559_0_0t6
private theorem n4559_0_0j7 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t7
private theorem n4559_0_0j8 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t8
private theorem n4559_0_0j9 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4559_0_0v (by simp) n4559_0_0t9
private theorem n4559_0_0j4 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4559_valid endpointValue4560_valid endpointPass4559_4
private theorem n4559_0_0j10 : SpanFeatureComponent (atomOwner ⟨4559,by decide⟩) 127 (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) (⟨133656603,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4559_valid endpointValue4560_valid endpointPass4559_10
theorem atomReplay4559 : Numerics.SpanFeatureBounds (atomOwner ⟨4559,by decide⟩) (atomSpan ⟨4559,by decide⟩) (atomLeft ⟨4559,by decide⟩) (atomRight ⟨4559,by decide⟩) := by
  have hs : atomSpan ⟨4559,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4559,by decide⟩ = (⟨28869384907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4559,by decide⟩ = (⟨133656603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4559_0_0j0
  · exact n4559_0_0j1
  · exact n4559_0_0j2
  · exact n4559_0_0j3
  · exact n4559_0_0j4
  · exact n4559_0_0j5
  · exact n4559_0_0j6
  · exact n4559_0_0j7
  · exact n4559_0_0j8
  · exact n4559_0_0j9
  · exact n4559_0_0j10
private theorem n4560_0_0j0 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t0
private theorem n4560_0_0j1 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t1
private theorem n4560_0_0j2 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t2
private theorem n4560_0_0j3 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t3
private theorem n4560_0_0j5 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t5
private theorem n4560_0_0j6 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4560_0_0v (fun _ => activeSpan127) n4560_0_0t6
private theorem n4560_0_0j7 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t7
private theorem n4560_0_0j8 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t8
private theorem n4560_0_0j9 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4560_0_0v (by simp) n4560_0_0t9
private theorem n4560_0_0j4 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4560_valid endpointValue4561_valid endpointPass4560_4
private theorem n4560_0_0j10 : SpanFeatureComponent (atomOwner ⟨4560,by decide⟩) 127 (⟨133656603,209715200,by decide,by decide⟩ : ℚ) (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4560_valid endpointValue4561_valid endpointPass4560_10
theorem atomReplay4560 : Numerics.SpanFeatureBounds (atomOwner ⟨4560,by decide⟩) (atomSpan ⟨4560,by decide⟩) (atomLeft ⟨4560,by decide⟩) (atomRight ⟨4560,by decide⟩) := by
  have hs : atomSpan ⟨4560,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4560,by decide⟩ = (⟨133656603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4560,by decide⟩ = (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4560_0_0j0
  · exact n4560_0_0j1
  · exact n4560_0_0j2
  · exact n4560_0_0j3
  · exact n4560_0_0j4
  · exact n4560_0_0j5
  · exact n4560_0_0j6
  · exact n4560_0_0j7
  · exact n4560_0_0j8
  · exact n4560_0_0j9
  · exact n4560_0_0j10
private theorem n4561_0_0j0 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t0
private theorem n4561_0_0j1 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t1
private theorem n4561_0_0j2 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t2
private theorem n4561_0_0j3 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t3
private theorem n4561_0_0j5 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t5
private theorem n4561_0_0j6 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4561_0_0v (fun _ => activeSpan127) n4561_0_0t6
private theorem n4561_0_0j7 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t7
private theorem n4561_0_0j8 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t8
private theorem n4561_0_0j9 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4561_0_0v (by simp) n4561_0_0t9
private theorem n4561_0_0j4 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4561_valid endpointValue4562_valid endpointPass4561_4
private theorem n4561_0_0j10 : SpanFeatureComponent (atomOwner ⟨4561,by decide⟩) 127 (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) (⟨7048513,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4561_valid endpointValue4562_valid endpointPass4561_10
theorem atomReplay4561 : Numerics.SpanFeatureBounds (atomOwner ⟨4561,by decide⟩) (atomSpan ⟨4561,by decide⟩) (atomLeft ⟨4561,by decide⟩) (atomRight ⟨4561,by decide⟩) := by
  have hs : atomSpan ⟨4561,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4561,by decide⟩ = (⟨28870267697,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4561,by decide⟩ = (⟨7048513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4561_0_0j0
  · exact n4561_0_0j1
  · exact n4561_0_0j2
  · exact n4561_0_0j3
  · exact n4561_0_0j4
  · exact n4561_0_0j5
  · exact n4561_0_0j6
  · exact n4561_0_0j7
  · exact n4561_0_0j8
  · exact n4561_0_0j9
  · exact n4561_0_0j10
private theorem n4562_0_0j0 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t0
private theorem n4562_0_0j1 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t1
private theorem n4562_0_0j2 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t2
private theorem n4562_0_0j3 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t3
private theorem n4562_0_0j5 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t5
private theorem n4562_0_0j6 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4562_0_0v (fun _ => activeSpan127) n4562_0_0t6
private theorem n4562_0_0j7 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t7
private theorem n4562_0_0j8 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t8
private theorem n4562_0_0j9 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4562_0_0v (by simp) n4562_0_0t9
private theorem n4562_0_0j4 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4562_valid endpointValue4563_valid endpointPass4562_4
private theorem n4562_0_0j10 : SpanFeatureComponent (atomOwner ⟨4562,by decide⟩) 127 (⟨7048513,11059200,by decide,by decide⟩ : ℚ) (⟨213860377,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4562_valid endpointValue4563_valid endpointPass4562_10
theorem atomReplay4562 : Numerics.SpanFeatureBounds (atomOwner ⟨4562,by decide⟩) (atomSpan ⟨4562,by decide⟩) (atomLeft ⟨4562,by decide⟩) (atomRight ⟨4562,by decide⟩) := by
  have hs : atomSpan ⟨4562,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4562,by decide⟩ = (⟨7048513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4562,by decide⟩ = (⟨213860377,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4562_0_0j0
  · exact n4562_0_0j1
  · exact n4562_0_0j2
  · exact n4562_0_0j3
  · exact n4562_0_0j4
  · exact n4562_0_0j5
  · exact n4562_0_0j6
  · exact n4562_0_0j7
  · exact n4562_0_0j8
  · exact n4562_0_0j9
  · exact n4562_0_0j10
private theorem n4563_0_0j0 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t0
private theorem n4563_0_0j1 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t1
private theorem n4563_0_0j2 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t2
private theorem n4563_0_0j3 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t3
private theorem n4563_0_0j5 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t5
private theorem n4563_0_0j6 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4563_0_0v (fun _ => activeSpan127) n4563_0_0t6
private theorem n4563_0_0j7 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t7
private theorem n4563_0_0j8 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t8
private theorem n4563_0_0j9 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4563_0_0v (by simp) n4563_0_0t9
private theorem n4563_0_0j4 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4563_valid endpointValue4564_valid endpointPass4563_4
private theorem n4563_0_0j10 : SpanFeatureComponent (atomOwner ⟨4563,by decide⟩) 127 (⟨213860377,335544320,by decide,by decide⟩ : ℚ) (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4563_valid endpointValue4564_valid endpointPass4563_10
theorem atomReplay4563 : Numerics.SpanFeatureBounds (atomOwner ⟨4563,by decide⟩) (atomSpan ⟨4563,by decide⟩) (atomLeft ⟨4563,by decide⟩) (atomRight ⟨4563,by decide⟩) := by
  have hs : atomSpan ⟨4563,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4563,by decide⟩ = (⟨213860377,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4563,by decide⟩ = (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4563_0_0j0
  · exact n4563_0_0j1
  · exact n4563_0_0j2
  · exact n4563_0_0j3
  · exact n4563_0_0j4
  · exact n4563_0_0j5
  · exact n4563_0_0j6
  · exact n4563_0_0j7
  · exact n4563_0_0j8
  · exact n4563_0_0j9
  · exact n4563_0_0j10
private theorem n4564_0_0j0 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t0
private theorem n4564_0_0j1 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t1
private theorem n4564_0_0j2 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t2
private theorem n4564_0_0j3 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t3
private theorem n4564_0_0j5 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t5
private theorem n4564_0_0j6 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4564_0_0v (fun _ => activeSpan127) n4564_0_0t6
private theorem n4564_0_0j7 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t7
private theorem n4564_0_0j8 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t8
private theorem n4564_0_0j9 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4564_0_0v (by simp) n4564_0_0t9
private theorem n4564_0_0j4 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4564_valid endpointValue4565_valid endpointPass4564_4
private theorem n4564_0_0j10 : SpanFeatureComponent (atomOwner ⟨4564,by decide⟩) 127 (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4564_valid endpointValue4565_valid endpointPass4564_10
theorem atomReplay4564 : Numerics.SpanFeatureBounds (atomOwner ⟨4564,by decide⟩) (atomSpan ⟨4564,by decide⟩) (atomLeft ⟨4564,by decide⟩) (atomRight ⟨4564,by decide⟩) := by
  have hs : atomSpan ⟨4564,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4564,by decide⟩ = (⟨3608949079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4564,by decide⟩ = (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4564_0_0j0
  · exact n4564_0_0j1
  · exact n4564_0_0j2
  · exact n4564_0_0j3
  · exact n4564_0_0j4
  · exact n4564_0_0j5
  · exact n4564_0_0j6
  · exact n4564_0_0j7
  · exact n4564_0_0j8
  · exact n4564_0_0j9
  · exact n4564_0_0j10
private theorem n4565_0_0j0 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t0
private theorem n4565_0_0j1 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t1
private theorem n4565_0_0j2 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t2
private theorem n4565_0_0j3 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t3
private theorem n4565_0_0j5 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t5
private theorem n4565_0_0j6 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4565_0_0v (fun _ => activeSpan127) n4565_0_0t6
private theorem n4565_0_0j7 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t7
private theorem n4565_0_0j8 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t8
private theorem n4565_0_0j9 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4565_0_0v (by simp) n4565_0_0t9
private theorem n4565_0_0j4 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4565_valid endpointValue4566_valid endpointPass4565_4
private theorem n4565_0_0j10 : SpanFeatureComponent (atomOwner ⟨4565,by decide⟩) 127 (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) (⟨16708609,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4565_valid endpointValue4566_valid endpointPass4565_10
theorem atomReplay4565 : Numerics.SpanFeatureBounds (atomOwner ⟨4565,by decide⟩) (atomSpan ⟨4565,by decide⟩) (atomLeft ⟨4565,by decide⟩) (atomRight ⟨4565,by decide⟩) := by
  have hs : atomSpan ⟨4565,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4565,by decide⟩ = (⟨28872034453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4565,by decide⟩ = (⟨16708609,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4565_0_0j0
  · exact n4565_0_0j1
  · exact n4565_0_0j2
  · exact n4565_0_0j3
  · exact n4565_0_0j4
  · exact n4565_0_0j5
  · exact n4565_0_0j6
  · exact n4565_0_0j7
  · exact n4565_0_0j8
  · exact n4565_0_0j9
  · exact n4565_0_0j10
private theorem n4566_0_0j0 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t0
private theorem n4566_0_0j1 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t1
private theorem n4566_0_0j2 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t2
private theorem n4566_0_0j3 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t3
private theorem n4566_0_0j5 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t5
private theorem n4566_0_0j6 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4566_0_0v (fun _ => activeSpan127) n4566_0_0t6
private theorem n4566_0_0j7 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t7
private theorem n4566_0_0j8 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t8
private theorem n4566_0_0j9 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4566_0_0v (by simp) n4566_0_0t9
private theorem n4566_0_0j4 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4566_valid endpointValue4567_valid endpointPass4566_4
private theorem n4566_0_0j10 : SpanFeatureComponent (atomOwner ⟨4566,by decide⟩) 127 (⟨16708609,26214400,by decide,by decide⟩ : ℚ) (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4566_valid endpointValue4567_valid endpointPass4566_10
theorem atomReplay4566 : Numerics.SpanFeatureBounds (atomOwner ⟨4566,by decide⟩) (atomSpan ⟨4566,by decide⟩) (atomLeft ⟨4566,by decide⟩) (atomRight ⟨4566,by decide⟩) := by
  have hs : atomSpan ⟨4566,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4566,by decide⟩ = (⟨16708609,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4566,by decide⟩ = (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4566_0_0j0
  · exact n4566_0_0j1
  · exact n4566_0_0j2
  · exact n4566_0_0j3
  · exact n4566_0_0j4
  · exact n4566_0_0j5
  · exact n4566_0_0j6
  · exact n4566_0_0j7
  · exact n4566_0_0j8
  · exact n4566_0_0j9
  · exact n4566_0_0j10
private theorem n4567_0_0j0 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t0
private theorem n4567_0_0j1 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t1
private theorem n4567_0_0j2 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t2
private theorem n4567_0_0j3 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t3
private theorem n4567_0_0j5 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t5
private theorem n4567_0_0j6 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4567_0_0v (fun _ => activeSpan127) n4567_0_0t6
private theorem n4567_0_0j7 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t7
private theorem n4567_0_0j8 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t8
private theorem n4567_0_0j9 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4567_0_0v (by simp) n4567_0_0t9
private theorem n4567_0_0j4 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4567_valid endpointValue4568_valid endpointPass4567_4
private theorem n4567_0_0j10 : SpanFeatureComponent (atomOwner ⟨4567,by decide⟩) 127 (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4567_valid endpointValue4568_valid endpointPass4567_10
theorem atomReplay4567 : Numerics.SpanFeatureBounds (atomOwner ⟨4567,by decide⟩) (atomSpan ⟨4567,by decide⟩) (atomLeft ⟨4567,by decide⟩) (atomRight ⟨4567,by decide⟩) := by
  have hs : atomSpan ⟨4567,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4567,by decide⟩ = (⟨28872918323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4567,by decide⟩ = (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4567_0_0j0
  · exact n4567_0_0j1
  · exact n4567_0_0j2
  · exact n4567_0_0j3
  · exact n4567_0_0j4
  · exact n4567_0_0j5
  · exact n4567_0_0j6
  · exact n4567_0_0j7
  · exact n4567_0_0j8
  · exact n4567_0_0j9
  · exact n4567_0_0j10
private theorem n4568_0_0j0 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t0
private theorem n4568_0_0j1 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t1
private theorem n4568_0_0j2 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t2
private theorem n4568_0_0j3 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t3
private theorem n4568_0_0j5 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t5
private theorem n4568_0_0j6 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4568_0_0v (fun _ => activeSpan127) n4568_0_0t6
private theorem n4568_0_0j7 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t7
private theorem n4568_0_0j8 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t8
private theorem n4568_0_0j9 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4568_0_0v (by simp) n4568_0_0t9
private theorem n4568_0_0j4 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4568_valid endpointValue4569_valid endpointPass4568_4
private theorem n4568_0_0j10 : SpanFeatureComponent (atomOwner ⟨4568,by decide⟩) 127 (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4568_valid endpointValue4569_valid endpointPass4568_10
theorem atomReplay4568 : Numerics.SpanFeatureBounds (atomOwner ⟨4568,by decide⟩) (atomSpan ⟨4568,by decide⟩) (atomLeft ⟨4568,by decide⟩) (atomRight ⟨4568,by decide⟩) := by
  have hs : atomSpan ⟨4568,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4568,by decide⟩ = (⟨721834009,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4568,by decide⟩ = (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4568_0_0j0
  · exact n4568_0_0j1
  · exact n4568_0_0j2
  · exact n4568_0_0j3
  · exact n4568_0_0j4
  · exact n4568_0_0j5
  · exact n4568_0_0j6
  · exact n4568_0_0j7
  · exact n4568_0_0j8
  · exact n4568_0_0j9
  · exact n4568_0_0j10
private theorem n4569_0_0j0 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t0
private theorem n4569_0_0j1 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t1
private theorem n4569_0_0j2 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t2
private theorem n4569_0_0j3 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t3
private theorem n4569_0_0j5 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t5
private theorem n4569_0_0j6 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4569_0_0v (fun _ => activeSpan127) n4569_0_0t6
private theorem n4569_0_0j7 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t7
private theorem n4569_0_0j8 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t8
private theorem n4569_0_0j9 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4569_0_0v (by simp) n4569_0_0t9
private theorem n4569_0_0j4 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4569_valid endpointValue4570_valid endpointPass4569_4
private theorem n4569_0_0j10 : SpanFeatureComponent (atomOwner ⟨4569,by decide⟩) 127 (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) (⟨56395009,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4569_valid endpointValue4570_valid endpointPass4569_10
theorem atomReplay4569 : Numerics.SpanFeatureBounds (atomOwner ⟨4569,by decide⟩) (atomSpan ⟨4569,by decide⟩) (atomLeft ⟨4569,by decide⟩) (atomRight ⟨4569,by decide⟩) := by
  have hs : atomSpan ⟨4569,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4569,by decide⟩ = (⟨1069400091,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4569,by decide⟩ = (⟨56395009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4569_0_0j0
  · exact n4569_0_0j1
  · exact n4569_0_0j2
  · exact n4569_0_0j3
  · exact n4569_0_0j4
  · exact n4569_0_0j5
  · exact n4569_0_0j6
  · exact n4569_0_0j7
  · exact n4569_0_0j8
  · exact n4569_0_0j9
  · exact n4569_0_0j10
private theorem n4570_0_0j0 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t0
private theorem n4570_0_0j1 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t1
private theorem n4570_0_0j2 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t2
private theorem n4570_0_0j3 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t3
private theorem n4570_0_0j5 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t5
private theorem n4570_0_0j6 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4570_0_0v (fun _ => activeSpan127) n4570_0_0t6
private theorem n4570_0_0j7 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t7
private theorem n4570_0_0j8 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t8
private theorem n4570_0_0j9 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4570_0_0v (by simp) n4570_0_0t9
private theorem n4570_0_0j4 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4570_valid endpointValue4571_valid endpointPass4570_4
private theorem n4570_0_0j10 : SpanFeatureComponent (atomOwner ⟨4570,by decide⟩) 127 (⟨56395009,88473600,by decide,by decide⟩ : ℚ) (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4570_valid endpointValue4571_valid endpointPass4570_10
theorem atomReplay4570 : Numerics.SpanFeatureBounds (atomOwner ⟨4570,by decide⟩) (atomSpan ⟨4570,by decide⟩) (atomLeft ⟨4570,by decide⟩) (atomRight ⟨4570,by decide⟩) := by
  have hs : atomSpan ⟨4570,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4570,by decide⟩ = (⟨56395009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4570,by decide⟩ = (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4570_0_0j0
  · exact n4570_0_0j1
  · exact n4570_0_0j2
  · exact n4570_0_0j3
  · exact n4570_0_0j4
  · exact n4570_0_0j5
  · exact n4570_0_0j6
  · exact n4570_0_0j7
  · exact n4570_0_0j8
  · exact n4570_0_0j9
  · exact n4570_0_0j10
private theorem n4571_0_0j0 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t0
private theorem n4571_0_0j1 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t1
private theorem n4571_0_0j2 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t2
private theorem n4571_0_0j3 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t3
private theorem n4571_0_0j5 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t5
private theorem n4571_0_0j6 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4571_0_0v (fun _ => activeSpan127) n4571_0_0t6
private theorem n4571_0_0j7 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t7
private theorem n4571_0_0j8 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t8
private theorem n4571_0_0j9 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4571_0_0v (by simp) n4571_0_0t9
private theorem n4571_0_0j4 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4571_valid endpointValue4572_valid endpointPass4571_4
private theorem n4571_0_0j10 : SpanFeatureComponent (atomOwner ⟨4571,by decide⟩) 127 (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) (⟨133681153,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4571_valid endpointValue4572_valid endpointPass4571_10
theorem atomReplay4571 : Numerics.SpanFeatureBounds (atomOwner ⟨4571,by decide⟩) (atomSpan ⟨4571,by decide⟩) (atomLeft ⟨4571,by decide⟩) (atomRight ⟨4571,by decide⟩) := by
  have hs : atomSpan ⟨4571,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4571,by decide⟩ = (⟨28874686807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4571,by decide⟩ = (⟨133681153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4571_0_0j0
  · exact n4571_0_0j1
  · exact n4571_0_0j2
  · exact n4571_0_0j3
  · exact n4571_0_0j4
  · exact n4571_0_0j5
  · exact n4571_0_0j6
  · exact n4571_0_0j7
  · exact n4571_0_0j8
  · exact n4571_0_0j9
  · exact n4571_0_0j10
private theorem n4572_0_0j0 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t0
private theorem n4572_0_0j1 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t1
private theorem n4572_0_0j2 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t2
private theorem n4572_0_0j3 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t3
private theorem n4572_0_0j5 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t5
private theorem n4572_0_0j6 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4572_0_0v (fun _ => activeSpan127) n4572_0_0t6
private theorem n4572_0_0j7 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t7
private theorem n4572_0_0j8 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t8
private theorem n4572_0_0j9 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4572_0_0v (by simp) n4572_0_0t9
private theorem n4572_0_0j4 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4572_valid endpointValue4573_valid endpointPass4572_4
private theorem n4572_0_0j10 : SpanFeatureComponent (atomOwner ⟨4572,by decide⟩) 127 (⟨133681153,209715200,by decide,by decide⟩ : ℚ) (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4572_valid endpointValue4573_valid endpointPass4572_10
theorem atomReplay4572 : Numerics.SpanFeatureBounds (atomOwner ⟨4572,by decide⟩) (atomSpan ⟨4572,by decide⟩) (atomLeft ⟨4572,by decide⟩) (atomRight ⟨4572,by decide⟩) := by
  have hs : atomSpan ⟨4572,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4572,by decide⟩ = (⟨133681153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4572,by decide⟩ = (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4572_0_0j0
  · exact n4572_0_0j1
  · exact n4572_0_0j2
  · exact n4572_0_0j3
  · exact n4572_0_0j4
  · exact n4572_0_0j5
  · exact n4572_0_0j6
  · exact n4572_0_0j7
  · exact n4572_0_0j8
  · exact n4572_0_0j9
  · exact n4572_0_0j10
private theorem n4573_0_0j0 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t0
private theorem n4573_0_0j1 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t1
private theorem n4573_0_0j2 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t2
private theorem n4573_0_0j3 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t3
private theorem n4573_0_0j5 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t5
private theorem n4573_0_0j6 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4573_0_0v (fun _ => activeSpan127) n4573_0_0t6
private theorem n4573_0_0j7 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t7
private theorem n4573_0_0j8 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t8
private theorem n4573_0_0j9 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4573_0_0v (by simp) n4573_0_0t9
private theorem n4573_0_0j4 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4573_valid endpointValue4574_valid endpointPass4573_4
private theorem n4573_0_0j10 : SpanFeatureComponent (atomOwner ⟨4573,by decide⟩) 127 (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) (⟨451187713,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4573_valid endpointValue4574_valid endpointPass4573_10
theorem atomReplay4573 : Numerics.SpanFeatureBounds (atomOwner ⟨4573,by decide⟩) (atomSpan ⟨4573,by decide⟩) (atomLeft ⟨4573,by decide⟩) (atomRight ⟨4573,by decide⟩) := by
  have hs : atomSpan ⟨4573,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4573,by decide⟩ = (⟨1155022853,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4573,by decide⟩ = (⟨451187713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4573_0_0j0
  · exact n4573_0_0j1
  · exact n4573_0_0j2
  · exact n4573_0_0j3
  · exact n4573_0_0j4
  · exact n4573_0_0j5
  · exact n4573_0_0j6
  · exact n4573_0_0j7
  · exact n4573_0_0j8
  · exact n4573_0_0j9
  · exact n4573_0_0j10
private theorem n4574_0_0j0 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t0
private theorem n4574_0_0j1 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t1
private theorem n4574_0_0j2 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t2
private theorem n4574_0_0j3 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t3
private theorem n4574_0_0j5 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t5
private theorem n4574_0_0j6 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4574_0_0v (fun _ => activeSpan127) n4574_0_0t6
private theorem n4574_0_0j7 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t7
private theorem n4574_0_0j8 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t8
private theorem n4574_0_0j9 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4574_0_0v (by simp) n4574_0_0t9
private theorem n4574_0_0j4 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4574_valid endpointValue4575_valid endpointPass4574_4
private theorem n4574_0_0j10 : SpanFeatureComponent (atomOwner ⟨4574,by decide⟩) 127 (⟨451187713,707788800,by decide,by decide⟩ : ℚ) (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4574_valid endpointValue4575_valid endpointPass4574_10
theorem atomReplay4574 : Numerics.SpanFeatureBounds (atomOwner ⟨4574,by decide⟩) (atomSpan ⟨4574,by decide⟩) (atomLeft ⟨4574,by decide⟩) (atomRight ⟨4574,by decide⟩) := by
  have hs : atomSpan ⟨4574,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4574,by decide⟩ = (⟨451187713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4574,by decide⟩ = (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4574_0_0j0
  · exact n4574_0_0j1
  · exact n4574_0_0j2
  · exact n4574_0_0j3
  · exact n4574_0_0j4
  · exact n4574_0_0j5
  · exact n4574_0_0j6
  · exact n4574_0_0j7
  · exact n4574_0_0j8
  · exact n4574_0_0j9
  · exact n4574_0_0j10
private theorem n4575_0_0j0 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t0
private theorem n4575_0_0j1 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t1
private theorem n4575_0_0j2 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t2
private theorem n4575_0_0j3 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t3
private theorem n4575_0_0j5 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t5
private theorem n4575_0_0j6 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4575_0_0v (fun _ => activeSpan127) n4575_0_0t6
private theorem n4575_0_0j7 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t7
private theorem n4575_0_0j8 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t8
private theorem n4575_0_0j9 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4575_0_0v (by simp) n4575_0_0t9
private theorem n4575_0_0j4 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4575_valid endpointValue4576_valid endpointPass4575_4
private theorem n4575_0_0j10 : SpanFeatureComponent (atomOwner ⟨4575,by decide⟩) 127 (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4575_valid endpointValue4576_valid endpointPass4575_10
theorem atomReplay4575 : Numerics.SpanFeatureBounds (atomOwner ⟨4575,by decide⟩) (atomSpan ⟨4575,by decide⟩) (atomLeft ⟨4575,by decide⟩) (atomRight ⟨4575,by decide⟩) := by
  have hs : atomSpan ⟨4575,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4575,by decide⟩ = (⟨1069498369,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4575,by decide⟩ = (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4575_0_0j0
  · exact n4575_0_0j1
  · exact n4575_0_0j2
  · exact n4575_0_0j3
  · exact n4575_0_0j4
  · exact n4575_0_0j5
  · exact n4575_0_0j6
  · exact n4575_0_0j7
  · exact n4575_0_0j8
  · exact n4575_0_0j9
  · exact n4575_0_0j10

theorem replayPart142 : CoversIndices AtomReplayed 4544 4576 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4544 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4544
  · intro h
    exact atomReplay4545
  · intro h
    exact atomReplay4546
  · intro h
    exact atomReplay4547
  · intro h
    exact atomReplay4548
  · intro h
    exact atomReplay4549
  · intro h
    exact atomReplay4550
  · intro h
    exact atomReplay4551
  · intro h
    exact atomReplay4552
  · intro h
    exact atomReplay4553
  · intro h
    exact atomReplay4554
  · intro h
    exact atomReplay4555
  · intro h
    exact atomReplay4556
  · intro h
    exact atomReplay4557
  · intro h
    exact atomReplay4558
  · intro h
    exact atomReplay4559
  · intro h
    exact atomReplay4560
  · intro h
    exact atomReplay4561
  · intro h
    exact atomReplay4562
  · intro h
    exact atomReplay4563
  · intro h
    exact atomReplay4564
  · intro h
    exact atomReplay4565
  · intro h
    exact atomReplay4566
  · intro h
    exact atomReplay4567
  · intro h
    exact atomReplay4568
  · intro h
    exact atomReplay4569
  · intro h
    exact atomReplay4570
  · intro h
    exact atomReplay4571
  · intro h
    exact atomReplay4572
  · intro h
    exact atomReplay4573
  · intro h
    exact atomReplay4574
  · intro h
    exact atomReplay4575
end Frankl.CertificateFeature
