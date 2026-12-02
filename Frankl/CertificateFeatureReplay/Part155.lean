import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part155
import Frankl.CertificateFeatureReplay.Part153
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4960_0_0j0 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t0
private theorem n4960_0_0j1 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t1
private theorem n4960_0_0j2 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t2
private theorem n4960_0_0j3 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t3
private theorem n4960_0_0j5 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t5
private theorem n4960_0_0j6 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4960_0_0v (fun _ => activeSpan128) n4960_0_0t6
private theorem n4960_0_0j7 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t7
private theorem n4960_0_0j8 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t8
private theorem n4960_0_0j9 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4960_0_0v (by simp) n4960_0_0t9
private theorem n4960_0_0j4 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4960_valid endpointValue4961_valid endpointPass4960_4
private theorem n4960_0_0j10 : SpanFeatureComponent (atomOwner ⟨4960,by decide⟩) 128 (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4960_valid endpointValue4961_valid endpointPass4960_10
theorem atomReplay4960 : Numerics.SpanFeatureBounds (atomOwner ⟨4960,by decide⟩) (atomSpan ⟨4960,by decide⟩) (atomLeft ⟨4960,by decide⟩) (atomRight ⟨4960,by decide⟩) := by
  have hs : atomSpan ⟨4960,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4960,by decide⟩ = (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4960,by decide⟩ = (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4960_0_0j0
  · exact n4960_0_0j1
  · exact n4960_0_0j2
  · exact n4960_0_0j3
  · exact n4960_0_0j4
  · exact n4960_0_0j5
  · exact n4960_0_0j6
  · exact n4960_0_0j7
  · exact n4960_0_0j8
  · exact n4960_0_0j9
  · exact n4960_0_0j10
private theorem n4961_0_0j0 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t0
private theorem n4961_0_0j1 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t1
private theorem n4961_0_0j2 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t2
private theorem n4961_0_0j3 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t3
private theorem n4961_0_0j5 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t5
private theorem n4961_0_0j6 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4961_0_0v (fun _ => activeSpan128) n4961_0_0t6
private theorem n4961_0_0j7 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t7
private theorem n4961_0_0j8 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t8
private theorem n4961_0_0j9 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4961_0_0v (by simp) n4961_0_0t9
private theorem n4961_0_0j4 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4961_valid endpointValue4962_valid endpointPass4961_4
private theorem n4961_0_0j10 : SpanFeatureComponent (atomOwner ⟨4961,by decide⟩) 128 (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4961_valid endpointValue4962_valid endpointPass4961_10
theorem atomReplay4961 : Numerics.SpanFeatureBounds (atomOwner ⟨4961,by decide⟩) (atomSpan ⟨4961,by decide⟩) (atomLeft ⟨4961,by decide⟩) (atomRight ⟨4961,by decide⟩) := by
  have hs : atomSpan ⟨4961,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4961,by decide⟩ = (⟨3626837227,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4961,by decide⟩ = (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4961_0_0j0
  · exact n4961_0_0j1
  · exact n4961_0_0j2
  · exact n4961_0_0j3
  · exact n4961_0_0j4
  · exact n4961_0_0j5
  · exact n4961_0_0j6
  · exact n4961_0_0j7
  · exact n4961_0_0j8
  · exact n4961_0_0j9
  · exact n4961_0_0j10
private theorem n4962_0_0j0 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t0
private theorem n4962_0_0j1 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t1
private theorem n4962_0_0j2 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t2
private theorem n4962_0_0j3 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t3
private theorem n4962_0_0j5 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t5
private theorem n4962_0_0j6 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4962_0_0v (fun _ => activeSpan128) n4962_0_0t6
private theorem n4962_0_0j7 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t7
private theorem n4962_0_0j8 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t8
private theorem n4962_0_0j9 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4962_0_0v (by simp) n4962_0_0t9
private theorem n4962_0_0j4 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4962_valid endpointValue4963_valid endpointPass4962_4
private theorem n4962_0_0j10 : SpanFeatureComponent (atomOwner ⟨4962,by decide⟩) 128 (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) (⟨16791243,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4962_valid endpointValue4963_valid endpointPass4962_10
theorem atomReplay4962 : Numerics.SpanFeatureBounds (atomOwner ⟨4962,by decide⟩) (atomSpan ⟨4962,by decide⟩) (atomLeft ⟨4962,by decide⟩) (atomRight ⟨4962,by decide⟩) := by
  have hs : atomSpan ⟨4962,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4962,by decide⟩ = (⟨29014982173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4962,by decide⟩ = (⟨16791243,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4962_0_0j0
  · exact n4962_0_0j1
  · exact n4962_0_0j2
  · exact n4962_0_0j3
  · exact n4962_0_0j4
  · exact n4962_0_0j5
  · exact n4962_0_0j6
  · exact n4962_0_0j7
  · exact n4962_0_0j8
  · exact n4962_0_0j9
  · exact n4962_0_0j10
private theorem n4963_0_0j0 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t0
private theorem n4963_0_0j1 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t1
private theorem n4963_0_0j2 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t2
private theorem n4963_0_0j3 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t3
private theorem n4963_0_0j5 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t5
private theorem n4963_0_0j6 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4963_0_0v (fun _ => activeSpan128) n4963_0_0t6
private theorem n4963_0_0j7 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t7
private theorem n4963_0_0j8 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t8
private theorem n4963_0_0j9 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4963_0_0v (by simp) n4963_0_0t9
private theorem n4963_0_0j4 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4963_valid endpointValue4964_valid endpointPass4963_4
private theorem n4963_0_0j10 : SpanFeatureComponent (atomOwner ⟨4963,by decide⟩) 128 (⟨16791243,26214400,by decide,by decide⟩ : ℚ) (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4963_valid endpointValue4964_valid endpointPass4963_10
theorem atomReplay4963 : Numerics.SpanFeatureBounds (atomOwner ⟨4963,by decide⟩) (atomSpan ⟨4963,by decide⟩) (atomLeft ⟨4963,by decide⟩) (atomRight ⟨4963,by decide⟩) := by
  have hs : atomSpan ⟨4963,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4963,by decide⟩ = (⟨16791243,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4963,by decide⟩ = (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4963_0_0j0
  · exact n4963_0_0j1
  · exact n4963_0_0j2
  · exact n4963_0_0j3
  · exact n4963_0_0j4
  · exact n4963_0_0j5
  · exact n4963_0_0j6
  · exact n4963_0_0j7
  · exact n4963_0_0j8
  · exact n4963_0_0j9
  · exact n4963_0_0j10
private theorem n4964_0_0j0 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t0
private theorem n4964_0_0j1 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t1
private theorem n4964_0_0j2 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t2
private theorem n4964_0_0j3 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t3
private theorem n4964_0_0j5 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t5
private theorem n4964_0_0j6 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4964_0_0v (fun _ => activeSpan128) n4964_0_0t6
private theorem n4964_0_0j7 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t7
private theorem n4964_0_0j8 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t8
private theorem n4964_0_0j9 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4964_0_0v (by simp) n4964_0_0t9
private theorem n4964_0_0j4 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4964_valid endpointValue4965_valid endpointPass4964_4
private theorem n4964_0_0j10 : SpanFeatureComponent (atomOwner ⟨4964,by decide⟩) 128 (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4964_valid endpointValue4965_valid endpointPass4964_10
theorem atomReplay4964 : Numerics.SpanFeatureBounds (atomOwner ⟨4964,by decide⟩) (atomSpan ⟨4964,by decide⟩) (atomLeft ⟨4964,by decide⟩) (atomRight ⟨4964,by decide⟩) := by
  have hs : atomSpan ⟨4964,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4964,by decide⟩ = (⟨29015555003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4964,by decide⟩ = (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4964_0_0j0
  · exact n4964_0_0j1
  · exact n4964_0_0j2
  · exact n4964_0_0j3
  · exact n4964_0_0j4
  · exact n4964_0_0j5
  · exact n4964_0_0j6
  · exact n4964_0_0j7
  · exact n4964_0_0j8
  · exact n4964_0_0j9
  · exact n4964_0_0j10
private theorem n4965_0_0j0 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t0
private theorem n4965_0_0j1 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t1
private theorem n4965_0_0j2 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t2
private theorem n4965_0_0j3 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t3
private theorem n4965_0_0j5 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t5
private theorem n4965_0_0j6 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4965_0_0v (fun _ => activeSpan128) n4965_0_0t6
private theorem n4965_0_0j7 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t7
private theorem n4965_0_0j8 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t8
private theorem n4965_0_0j9 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4965_0_0v (by simp) n4965_0_0t9
private theorem n4965_0_0j4 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4965_valid endpointValue4966_valid endpointPass4965_4
private theorem n4965_0_0j10 : SpanFeatureComponent (atomOwner ⟨4965,by decide⟩) 128 (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4965_valid endpointValue4966_valid endpointPass4965_10
theorem atomReplay4965 : Numerics.SpanFeatureBounds (atomOwner ⟨4965,by decide⟩) (atomSpan ⟨4965,by decide⟩) (atomLeft ⟨4965,by decide⟩) (atomRight ⟨4965,by decide⟩) := by
  have hs : atomSpan ⟨4965,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4965,by decide⟩ = (⟨3626980433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4965,by decide⟩ = (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4965_0_0j0
  · exact n4965_0_0j1
  · exact n4965_0_0j2
  · exact n4965_0_0j3
  · exact n4965_0_0j4
  · exact n4965_0_0j5
  · exact n4965_0_0j6
  · exact n4965_0_0j7
  · exact n4965_0_0j8
  · exact n4965_0_0j9
  · exact n4965_0_0j10
private theorem n4966_0_0j0 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t0
private theorem n4966_0_0j1 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t1
private theorem n4966_0_0j2 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t2
private theorem n4966_0_0j3 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t3
private theorem n4966_0_0j5 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t5
private theorem n4966_0_0j6 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4966_0_0v (fun _ => activeSpan128) n4966_0_0t6
private theorem n4966_0_0j7 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t7
private theorem n4966_0_0j8 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t8
private theorem n4966_0_0j9 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4966_0_0v (by simp) n4966_0_0t9
private theorem n4966_0_0j4 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4966_valid endpointValue4967_valid endpointPass4966_4
private theorem n4966_0_0j10 : SpanFeatureComponent (atomOwner ⟨4966,by decide⟩) 128 (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) (⟨885511,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4966_valid endpointValue4967_valid endpointPass4966_10
theorem atomReplay4966 : Numerics.SpanFeatureBounds (atomOwner ⟨4966,by decide⟩) (atomSpan ⟨4966,by decide⟩) (atomLeft ⟨4966,by decide⟩) (atomRight ⟨4966,by decide⟩) := by
  have hs : atomSpan ⟨4966,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4966,by decide⟩ = (⟨1074671603,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4966,by decide⟩ = (⟨885511,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4966_0_0j0
  · exact n4966_0_0j1
  · exact n4966_0_0j2
  · exact n4966_0_0j3
  · exact n4966_0_0j4
  · exact n4966_0_0j5
  · exact n4966_0_0j6
  · exact n4966_0_0j7
  · exact n4966_0_0j8
  · exact n4966_0_0j9
  · exact n4966_0_0j10
private theorem n4967_0_0j0 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t0
private theorem n4967_0_0j1 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t1
private theorem n4967_0_0j2 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t2
private theorem n4967_0_0j3 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t3
private theorem n4967_0_0j5 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t5
private theorem n4967_0_0j6 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4967_0_0v (fun _ => activeSpan128) n4967_0_0t6
private theorem n4967_0_0j7 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t7
private theorem n4967_0_0j8 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t8
private theorem n4967_0_0j9 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4967_0_0v (by simp) n4967_0_0t9
private theorem n4967_0_0j4 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4967_valid endpointValue4968_valid endpointPass4967_4
private theorem n4967_0_0j10 : SpanFeatureComponent (atomOwner ⟨4967,by decide⟩) 128 (⟨885511,1382400,by decide,by decide⟩ : ℚ) (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4967_valid endpointValue4968_valid endpointPass4967_10
theorem atomReplay4967 : Numerics.SpanFeatureBounds (atomOwner ⟨4967,by decide⟩) (atomSpan ⟨4967,by decide⟩) (atomLeft ⟨4967,by decide⟩) (atomRight ⟨4967,by decide⟩) := by
  have hs : atomSpan ⟨4967,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4967,by decide⟩ = (⟨885511,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4967,by decide⟩ = (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4967_0_0j0
  · exact n4967_0_0j1
  · exact n4967_0_0j2
  · exact n4967_0_0j3
  · exact n4967_0_0j4
  · exact n4967_0_0j5
  · exact n4967_0_0j6
  · exact n4967_0_0j7
  · exact n4967_0_0j8
  · exact n4967_0_0j9
  · exact n4967_0_0j10
private theorem n4968_0_0j0 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t0
private theorem n4968_0_0j1 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t1
private theorem n4968_0_0j2 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t2
private theorem n4968_0_0j3 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t3
private theorem n4968_0_0j5 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t5
private theorem n4968_0_0j6 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4968_0_0v (fun _ => activeSpan128) n4968_0_0t6
private theorem n4968_0_0j7 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t7
private theorem n4968_0_0j8 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t8
private theorem n4968_0_0j9 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4968_0_0v (by simp) n4968_0_0t9
private theorem n4968_0_0j4 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4968_valid endpointValue4969_valid endpointPass4968_4
private theorem n4968_0_0j10 : SpanFeatureComponent (atomOwner ⟨4968,by decide⟩) 128 (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) (⟨134338013,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4968_valid endpointValue4969_valid endpointPass4968_10
theorem atomReplay4968 : Numerics.SpanFeatureBounds (atomOwner ⟨4968,by decide⟩) (atomSpan ⟨4968,by decide⟩) (atomLeft ⟨4968,by decide⟩) (atomRight ⟨4968,by decide⟩) := by
  have hs : atomSpan ⟨4968,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4968,by decide⟩ = (⟨29016716959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4968,by decide⟩ = (⟨134338013,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4968_0_0j0
  · exact n4968_0_0j1
  · exact n4968_0_0j2
  · exact n4968_0_0j3
  · exact n4968_0_0j4
  · exact n4968_0_0j5
  · exact n4968_0_0j6
  · exact n4968_0_0j7
  · exact n4968_0_0j8
  · exact n4968_0_0j9
  · exact n4968_0_0j10
private theorem n4969_0_0j0 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t0
private theorem n4969_0_0j1 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t1
private theorem n4969_0_0j2 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t2
private theorem n4969_0_0j3 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t3
private theorem n4969_0_0j5 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t5
private theorem n4969_0_0j6 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4969_0_0v (fun _ => activeSpan128) n4969_0_0t6
private theorem n4969_0_0j7 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t7
private theorem n4969_0_0j8 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t8
private theorem n4969_0_0j9 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4969_0_0v (by simp) n4969_0_0t9
private theorem n4969_0_0j4 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4969_valid endpointValue4970_valid endpointPass4969_4
private theorem n4969_0_0j10 : SpanFeatureComponent (atomOwner ⟨4969,by decide⟩) 128 (⟨134338013,209715200,by decide,by decide⟩ : ℚ) (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4969_valid endpointValue4970_valid endpointPass4969_10
theorem atomReplay4969 : Numerics.SpanFeatureBounds (atomOwner ⟨4969,by decide⟩) (atomSpan ⟨4969,by decide⟩) (atomLeft ⟨4969,by decide⟩) (atomRight ⟨4969,by decide⟩) := by
  have hs : atomSpan ⟨4969,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4969,by decide⟩ = (⟨134338013,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4969,by decide⟩ = (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4969_0_0j0
  · exact n4969_0_0j1
  · exact n4969_0_0j2
  · exact n4969_0_0j3
  · exact n4969_0_0j4
  · exact n4969_0_0j5
  · exact n4969_0_0j6
  · exact n4969_0_0j7
  · exact n4969_0_0j8
  · exact n4969_0_0j9
  · exact n4969_0_0j10
private theorem n4970_0_0j0 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t0
private theorem n4970_0_0j1 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t1
private theorem n4970_0_0j2 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t2
private theorem n4970_0_0j3 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t3
private theorem n4970_0_0j5 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t5
private theorem n4970_0_0j6 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4970_0_0v (fun _ => activeSpan128) n4970_0_0t6
private theorem n4970_0_0j7 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t7
private theorem n4970_0_0j8 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t8
private theorem n4970_0_0j9 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4970_0_0v (by simp) n4970_0_0t9
private theorem n4970_0_0j4 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4970_valid endpointValue4971_valid endpointPass4970_4
private theorem n4970_0_0j10 : SpanFeatureComponent (atomOwner ⟨4970,by decide⟩) 128 (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) (⟨453400039,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4970_valid endpointValue4971_valid endpointPass4970_10
theorem atomReplay4970 : Numerics.SpanFeatureBounds (atomOwner ⟨4970,by decide⟩) (atomSpan ⟨4970,by decide⟩) (atomLeft ⟨4970,by decide⟩) (atomRight ⟨4970,by decide⟩) := by
  have hs : atomSpan ⟨4970,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4970,by decide⟩ = (⟨29017305989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4970,by decide⟩ = (⟨453400039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4970_0_0j0
  · exact n4970_0_0j1
  · exact n4970_0_0j2
  · exact n4970_0_0j3
  · exact n4970_0_0j4
  · exact n4970_0_0j5
  · exact n4970_0_0j6
  · exact n4970_0_0j7
  · exact n4970_0_0j8
  · exact n4970_0_0j9
  · exact n4970_0_0j10
private theorem n4971_0_0j0 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t0
private theorem n4971_0_0j1 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t1
private theorem n4971_0_0j2 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t2
private theorem n4971_0_0j3 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t3
private theorem n4971_0_0j5 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t5
private theorem n4971_0_0j6 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4971_0_0v (fun _ => activeSpan128) n4971_0_0t6
private theorem n4971_0_0j7 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t7
private theorem n4971_0_0j8 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t8
private theorem n4971_0_0j9 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4971_0_0v (by simp) n4971_0_0t9
private theorem n4971_0_0j4 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4971_valid endpointValue4972_valid endpointPass4971_4
private theorem n4971_0_0j10 : SpanFeatureComponent (atomOwner ⟨4971,by decide⟩) 128 (⟨453400039,707788800,by decide,by decide⟩ : ℚ) (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4971_valid endpointValue4972_valid endpointPass4971_10
theorem atomReplay4971 : Numerics.SpanFeatureBounds (atomOwner ⟨4971,by decide⟩) (atomSpan ⟨4971,by decide⟩) (atomLeft ⟨4971,by decide⟩) (atomRight ⟨4971,by decide⟩) := by
  have hs : atomSpan ⟨4971,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4971,by decide⟩ = (⟨453400039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4971,by decide⟩ = (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4971_0_0j0
  · exact n4971_0_0j1
  · exact n4971_0_0j2
  · exact n4971_0_0j3
  · exact n4971_0_0j4
  · exact n4971_0_0j5
  · exact n4971_0_0j6
  · exact n4971_0_0j7
  · exact n4971_0_0j8
  · exact n4971_0_0j9
  · exact n4971_0_0j10
private theorem n4972_0_0j0 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t0
private theorem n4972_0_0j1 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t1
private theorem n4972_0_0j2 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t2
private theorem n4972_0_0j3 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t3
private theorem n4972_0_0j5 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t5
private theorem n4972_0_0j6 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4972_0_0v (fun _ => activeSpan128) n4972_0_0t6
private theorem n4972_0_0j7 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t7
private theorem n4972_0_0j8 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t8
private theorem n4972_0_0j9 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4972_0_0v (by simp) n4972_0_0t9
private theorem n4972_0_0j4 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4972_valid endpointValue4973_valid endpointPass4972_4
private theorem n4972_0_0j10 : SpanFeatureComponent (atomOwner ⟨4972,by decide⟩) 128 (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4972_valid endpointValue4973_valid endpointPass4972_10
theorem atomReplay4972 : Numerics.SpanFeatureBounds (atomOwner ⟨4972,by decide⟩) (atomSpan ⟨4972,by decide⟩) (atomLeft ⟨4972,by decide⟩) (atomRight ⟨4972,by decide⟩) := by
  have hs : atomSpan ⟨4972,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4972,by decide⟩ = (⟨1074737049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4972,by decide⟩ = (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4972_0_0j0
  · exact n4972_0_0j1
  · exact n4972_0_0j2
  · exact n4972_0_0j3
  · exact n4972_0_0j4
  · exact n4972_0_0j5
  · exact n4972_0_0j6
  · exact n4972_0_0j7
  · exact n4972_0_0j8
  · exact n4972_0_0j9
  · exact n4972_0_0j10
private theorem n4973_0_0j0 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t0
private theorem n4973_0_0j1 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t1
private theorem n4973_0_0j2 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t2
private theorem n4973_0_0j3 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t3
private theorem n4973_0_0j5 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t5
private theorem n4973_0_0j6 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4973_0_0v (fun _ => activeSpan128) n4973_0_0t6
private theorem n4973_0_0j7 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t7
private theorem n4973_0_0j8 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t8
private theorem n4973_0_0j9 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4973_0_0v (by simp) n4973_0_0t9
private theorem n4973_0_0j4 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4973_valid endpointValue4974_valid endpointPass4973_4
private theorem n4973_0_0j10 : SpanFeatureComponent (atomOwner ⟨4973,by decide⟩) 128 (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4973_valid endpointValue4974_valid endpointPass4973_10
theorem atomReplay4973 : Numerics.SpanFeatureBounds (atomOwner ⟨4973,by decide⟩) (atomSpan ⟨4973,by decide⟩) (atomLeft ⟨4973,by decide⟩) (atomRight ⟨4973,by decide⟩) := by
  have hs : atomSpan ⟨4973,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4973,by decide⟩ = (⟨3627274933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4973,by decide⟩ = (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4973_0_0j0
  · exact n4973_0_0j1
  · exact n4973_0_0j2
  · exact n4973_0_0j3
  · exact n4973_0_0j4
  · exact n4973_0_0j5
  · exact n4973_0_0j6
  · exact n4973_0_0j7
  · exact n4973_0_0j8
  · exact n4973_0_0j9
  · exact n4973_0_0j10
private theorem n4974_0_0j0 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t0
private theorem n4974_0_0j1 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t1
private theorem n4974_0_0j2 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t2
private theorem n4974_0_0j3 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t3
private theorem n4974_0_0j5 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t5
private theorem n4974_0_0j6 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4974_0_0v (fun _ => activeSpan128) n4974_0_0t6
private theorem n4974_0_0j7 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t7
private theorem n4974_0_0j8 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t8
private theorem n4974_0_0j9 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4974_0_0v (by simp) n4974_0_0t9
private theorem n4974_0_0j4 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4974_valid endpointValue4975_valid endpointPass4974_4
private theorem n4974_0_0j10 : SpanFeatureComponent (atomOwner ⟨4974,by decide⟩) 128 (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) (⟨2099161,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4974_valid endpointValue4975_valid endpointPass4974_10
theorem atomReplay4974 : Numerics.SpanFeatureBounds (atomOwner ⟨4974,by decide⟩) (atomSpan ⟨4974,by decide⟩) (atomLeft ⟨4974,by decide⟩) (atomRight ⟨4974,by decide⟩) := by
  have hs : atomSpan ⟨4974,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4974,by decide⟩ = (⟨29018499913,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4974,by decide⟩ = (⟨2099161,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4974_0_0j0
  · exact n4974_0_0j1
  · exact n4974_0_0j2
  · exact n4974_0_0j3
  · exact n4974_0_0j4
  · exact n4974_0_0j5
  · exact n4974_0_0j6
  · exact n4974_0_0j7
  · exact n4974_0_0j8
  · exact n4974_0_0j9
  · exact n4974_0_0j10
private theorem n4975_0_0j0 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t0
private theorem n4975_0_0j1 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t1
private theorem n4975_0_0j2 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t2
private theorem n4975_0_0j3 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t3
private theorem n4975_0_0j5 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t5
private theorem n4975_0_0j6 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4975_0_0v (fun _ => activeSpan128) n4975_0_0t6
private theorem n4975_0_0j7 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t7
private theorem n4975_0_0j8 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t8
private theorem n4975_0_0j9 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4975_0_0v (by simp) n4975_0_0t9
private theorem n4975_0_0j4 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4975_valid endpointValue4976_valid endpointPass4975_4
private theorem n4975_0_0j10 : SpanFeatureComponent (atomOwner ⟨4975,by decide⟩) 128 (⟨2099161,3276800,by decide,by decide⟩ : ℚ) (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4975_valid endpointValue4976_valid endpointPass4975_10
theorem atomReplay4975 : Numerics.SpanFeatureBounds (atomOwner ⟨4975,by decide⟩) (atomSpan ⟨4975,by decide⟩) (atomLeft ⟨4975,by decide⟩) (atomRight ⟨4975,by decide⟩) := by
  have hs : atomSpan ⟨4975,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4975,by decide⟩ = (⟨2099161,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4975,by decide⟩ = (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4975_0_0j0
  · exact n4975_0_0j1
  · exact n4975_0_0j2
  · exact n4975_0_0j3
  · exact n4975_0_0j4
  · exact n4975_0_0j5
  · exact n4975_0_0j6
  · exact n4975_0_0j7
  · exact n4975_0_0j8
  · exact n4975_0_0j9
  · exact n4975_0_0j10
private theorem n4976_0_0j0 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t0
private theorem n4976_0_0j1 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t1
private theorem n4976_0_0j2 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t2
private theorem n4976_0_0j3 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t3
private theorem n4976_0_0j5 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t5
private theorem n4976_0_0j6 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4976_0_0v (fun _ => activeSpan128) n4976_0_0t6
private theorem n4976_0_0j7 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t7
private theorem n4976_0_0j8 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t8
private theorem n4976_0_0j9 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4976_0_0v (by simp) n4976_0_0t9
private theorem n4976_0_0j4 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4976_valid endpointValue4977_valid endpointPass4976_4
private theorem n4976_0_0j10 : SpanFeatureComponent (atomOwner ⟨4976,by decide⟩) 128 (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4976_valid endpointValue4977_valid endpointPass4976_10
theorem atomReplay4976 : Numerics.SpanFeatureBounds (atomOwner ⟨4976,by decide⟩) (atomSpan ⟨4976,by decide⟩) (atomLeft ⟨4976,by decide⟩) (atomRight ⟨4976,by decide⟩) := by
  have hs : atomSpan ⟨4976,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4976,by decide⟩ = (⟨29019104711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4976,by decide⟩ = (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4976_0_0j0
  · exact n4976_0_0j1
  · exact n4976_0_0j2
  · exact n4976_0_0j3
  · exact n4976_0_0j4
  · exact n4976_0_0j5
  · exact n4976_0_0j6
  · exact n4976_0_0j7
  · exact n4976_0_0j8
  · exact n4976_0_0j9
  · exact n4976_0_0j10
private theorem n4977_0_0j0 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t0
private theorem n4977_0_0j1 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t1
private theorem n4977_0_0j2 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t2
private theorem n4977_0_0j3 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t3
private theorem n4977_0_0j5 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t5
private theorem n4977_0_0j6 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4977_0_0v (fun _ => activeSpan128) n4977_0_0t6
private theorem n4977_0_0j7 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t7
private theorem n4977_0_0j8 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t8
private theorem n4977_0_0j9 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4977_0_0v (by simp) n4977_0_0t9
private theorem n4977_0_0j4 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4977_valid endpointValue4978_valid endpointPass4977_4
private theorem n4977_0_0j10 : SpanFeatureComponent (atomOwner ⟨4977,by decide⟩) 128 (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4977_valid endpointValue4978_valid endpointPass4977_10
theorem atomReplay4977 : Numerics.SpanFeatureBounds (atomOwner ⟨4977,by decide⟩) (atomSpan ⟨4977,by decide⟩) (atomLeft ⟨4977,by decide⟩) (atomRight ⟨4977,by decide⟩) := by
  have hs : atomSpan ⟨4977,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4977,by decide⟩ = (⟨3627426131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4977,by decide⟩ = (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4977_0_0j0
  · exact n4977_0_0j1
  · exact n4977_0_0j2
  · exact n4977_0_0j3
  · exact n4977_0_0j4
  · exact n4977_0_0j5
  · exact n4977_0_0j6
  · exact n4977_0_0j7
  · exact n4977_0_0j8
  · exact n4977_0_0j9
  · exact n4977_0_0j10
private theorem n4978_0_0j0 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t0
private theorem n4978_0_0j1 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t1
private theorem n4978_0_0j2 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t2
private theorem n4978_0_0j3 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t3
private theorem n4978_0_0j5 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t5
private theorem n4978_0_0j6 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4978_0_0v (fun _ => activeSpan128) n4978_0_0t6
private theorem n4978_0_0j7 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t7
private theorem n4978_0_0j8 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t8
private theorem n4978_0_0j9 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4978_0_0v (by simp) n4978_0_0t9
private theorem n4978_0_0j4 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4978_valid endpointValue4979_valid endpointPass4978_4
private theorem n4978_0_0j10 : SpanFeatureComponent (atomOwner ⟨4978,by decide⟩) 128 (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) (⟨453437837,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4978_valid endpointValue4979_valid endpointPass4978_10
theorem atomReplay4978 : Numerics.SpanFeatureBounds (atomOwner ⟨4978,by decide⟩) (atomSpan ⟨4978,by decide⟩) (atomLeft ⟨4978,by decide⟩) (atomRight ⟨4978,by decide⟩) := by
  have hs : atomSpan ⟨4978,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4978,by decide⟩ = (⟨1074804247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4978,by decide⟩ = (⟨453437837,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4978_0_0j0
  · exact n4978_0_0j1
  · exact n4978_0_0j2
  · exact n4978_0_0j3
  · exact n4978_0_0j4
  · exact n4978_0_0j5
  · exact n4978_0_0j6
  · exact n4978_0_0j7
  · exact n4978_0_0j8
  · exact n4978_0_0j9
  · exact n4978_0_0j10
private theorem n4979_0_0j0 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t0
private theorem n4979_0_0j1 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t1
private theorem n4979_0_0j2 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t2
private theorem n4979_0_0j3 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t3
private theorem n4979_0_0j5 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t5
private theorem n4979_0_0j6 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4979_0_0v (fun _ => activeSpan128) n4979_0_0t6
private theorem n4979_0_0j7 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t7
private theorem n4979_0_0j8 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t8
private theorem n4979_0_0j9 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4979_0_0v (by simp) n4979_0_0t9
private theorem n4979_0_0j4 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4979_valid endpointValue4980_valid endpointPass4979_4
private theorem n4979_0_0j10 : SpanFeatureComponent (atomOwner ⟨4979,by decide⟩) 128 (⟨453437837,707788800,by decide,by decide⟩ : ℚ) (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4979_valid endpointValue4980_valid endpointPass4979_10
theorem atomReplay4979 : Numerics.SpanFeatureBounds (atomOwner ⟨4979,by decide⟩) (atomSpan ⟨4979,by decide⟩) (atomLeft ⟨4979,by decide⟩) (atomRight ⟨4979,by decide⟩) := by
  have hs : atomSpan ⟨4979,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4979,by decide⟩ = (⟨453437837,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4979,by decide⟩ = (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4979_0_0j0
  · exact n4979_0_0j1
  · exact n4979_0_0j2
  · exact n4979_0_0j3
  · exact n4979_0_0j4
  · exact n4979_0_0j5
  · exact n4979_0_0j6
  · exact n4979_0_0j7
  · exact n4979_0_0j8
  · exact n4979_0_0j9
  · exact n4979_0_0j10
private theorem n4980_0_0j0 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t0
private theorem n4980_0_0j1 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t1
private theorem n4980_0_0j2 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t2
private theorem n4980_0_0j3 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t3
private theorem n4980_0_0j5 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t5
private theorem n4980_0_0j6 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4980_0_0v (fun _ => activeSpan128) n4980_0_0t6
private theorem n4980_0_0j7 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t7
private theorem n4980_0_0j8 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t8
private theorem n4980_0_0j9 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4980_0_0v (by simp) n4980_0_0t9
private theorem n4980_0_0j4 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4980_valid endpointValue4981_valid endpointPass4980_4
private theorem n4980_0_0j10 : SpanFeatureComponent (atomOwner ⟨4980,by decide⟩) 128 (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) (⟨134354811,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4980_valid endpointValue4981_valid endpointPass4980_10
theorem atomReplay4980 : Numerics.SpanFeatureBounds (atomOwner ⟨4980,by decide⟩) (atomSpan ⟨4980,by decide⟩) (atomLeft ⟨4980,by decide⟩) (atomRight ⟨4980,by decide⟩) := by
  have hs : atomSpan ⟨4980,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4980,by decide⟩ = (⟨29020329739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4980,by decide⟩ = (⟨134354811,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4980_0_0j0
  · exact n4980_0_0j1
  · exact n4980_0_0j2
  · exact n4980_0_0j3
  · exact n4980_0_0j4
  · exact n4980_0_0j5
  · exact n4980_0_0j6
  · exact n4980_0_0j7
  · exact n4980_0_0j8
  · exact n4980_0_0j9
  · exact n4980_0_0j10
private theorem n4981_0_0j0 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t0
private theorem n4981_0_0j1 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t1
private theorem n4981_0_0j2 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t2
private theorem n4981_0_0j3 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t3
private theorem n4981_0_0j5 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t5
private theorem n4981_0_0j6 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4981_0_0v (fun _ => activeSpan128) n4981_0_0t6
private theorem n4981_0_0j7 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t7
private theorem n4981_0_0j8 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t8
private theorem n4981_0_0j9 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4981_0_0v (by simp) n4981_0_0t9
private theorem n4981_0_0j4 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4981_valid endpointValue4982_valid endpointPass4981_4
private theorem n4981_0_0j10 : SpanFeatureComponent (atomOwner ⟨4981,by decide⟩) 128 (⟨134354811,209715200,by decide,by decide⟩ : ℚ) (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4981_valid endpointValue4982_valid endpointPass4981_10
theorem atomReplay4981 : Numerics.SpanFeatureBounds (atomOwner ⟨4981,by decide⟩) (atomSpan ⟨4981,by decide⟩) (atomLeft ⟨4981,by decide⟩) (atomRight ⟨4981,by decide⟩) := by
  have hs : atomSpan ⟨4981,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4981,by decide⟩ = (⟨134354811,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4981,by decide⟩ = (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4981_0_0j0
  · exact n4981_0_0j1
  · exact n4981_0_0j2
  · exact n4981_0_0j3
  · exact n4981_0_0j4
  · exact n4981_0_0j5
  · exact n4981_0_0j6
  · exact n4981_0_0j7
  · exact n4981_0_0j8
  · exact n4981_0_0j9
  · exact n4981_0_0j10
private theorem n4982_0_0j0 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t0
private theorem n4982_0_0j1 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t1
private theorem n4982_0_0j2 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t2
private theorem n4982_0_0j3 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t3
private theorem n4982_0_0j5 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t5
private theorem n4982_0_0j6 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4982_0_0v (fun _ => activeSpan128) n4982_0_0t6
private theorem n4982_0_0j7 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t7
private theorem n4982_0_0j8 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t8
private theorem n4982_0_0j9 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4982_0_0v (by simp) n4982_0_0t9
private theorem n4982_0_0j4 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4982_valid endpointValue4983_valid endpointPass4982_4
private theorem n4982_0_0j10 : SpanFeatureComponent (atomOwner ⟨4982,by decide⟩) 128 (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) (⟨7085269,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4982_valid endpointValue4983_valid endpointPass4982_10
theorem atomReplay4982 : Numerics.SpanFeatureBounds (atomOwner ⟨4982,by decide⟩) (atomSpan ⟨4982,by decide⟩) (atomLeft ⟨4982,by decide⟩) (atomRight ⟨4982,by decide⟩) := by
  have hs : atomSpan ⟨4982,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4982,by decide⟩ = (⟨29020949873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4982,by decide⟩ = (⟨7085269,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4982_0_0j0
  · exact n4982_0_0j1
  · exact n4982_0_0j2
  · exact n4982_0_0j3
  · exact n4982_0_0j4
  · exact n4982_0_0j5
  · exact n4982_0_0j6
  · exact n4982_0_0j7
  · exact n4982_0_0j8
  · exact n4982_0_0j9
  · exact n4982_0_0j10
private theorem n4983_0_0j0 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t0
private theorem n4983_0_0j1 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t1
private theorem n4983_0_0j2 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t2
private theorem n4983_0_0j3 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t3
private theorem n4983_0_0j5 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t5
private theorem n4983_0_0j6 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4983_0_0v (fun _ => activeSpan128) n4983_0_0t6
private theorem n4983_0_0j7 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t7
private theorem n4983_0_0j8 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t8
private theorem n4983_0_0j9 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4983_0_0v (by simp) n4983_0_0t9
private theorem n4983_0_0j4 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4983_valid endpointValue4984_valid endpointPass4983_4
private theorem n4983_0_0j10 : SpanFeatureComponent (atomOwner ⟨4983,by decide⟩) 128 (⟨7085269,11059200,by decide,by decide⟩ : ℚ) (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4983_valid endpointValue4984_valid endpointPass4983_10
theorem atomReplay4983 : Numerics.SpanFeatureBounds (atomOwner ⟨4983,by decide⟩) (atomSpan ⟨4983,by decide⟩) (atomLeft ⟨4983,by decide⟩) (atomRight ⟨4983,by decide⟩) := by
  have hs : atomSpan ⟨4983,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4983,by decide⟩ = (⟨7085269,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4983,by decide⟩ = (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4983_0_0j0
  · exact n4983_0_0j1
  · exact n4983_0_0j2
  · exact n4983_0_0j3
  · exact n4983_0_0j4
  · exact n4983_0_0j5
  · exact n4983_0_0j6
  · exact n4983_0_0j7
  · exact n4983_0_0j8
  · exact n4983_0_0j9
  · exact n4983_0_0j10
private theorem n4984_0_0j0 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t0
private theorem n4984_0_0j1 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t1
private theorem n4984_0_0j2 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t2
private theorem n4984_0_0j3 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t3
private theorem n4984_0_0j5 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t5
private theorem n4984_0_0j6 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4984_0_0v (fun _ => activeSpan128) n4984_0_0t6
private theorem n4984_0_0j7 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t7
private theorem n4984_0_0j8 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t8
private theorem n4984_0_0j9 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4984_0_0v (by simp) n4984_0_0t9
private theorem n4984_0_0j4 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4984_valid endpointValue4985_valid endpointPass4984_4
private theorem n4984_0_0j10 : SpanFeatureComponent (atomOwner ⟨4984,by decide⟩) 128 (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4984_valid endpointValue4985_valid endpointPass4984_10
theorem atomReplay4984 : Numerics.SpanFeatureBounds (atomOwner ⟨4984,by decide⟩) (atomSpan ⟨4984,by decide⟩) (atomLeft ⟨4984,by decide⟩) (atomRight ⟨4984,by decide⟩) := by
  have hs : atomSpan ⟨4984,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4984,by decide⟩ = (⟨1074873149,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4984,by decide⟩ = (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4984_0_0j0
  · exact n4984_0_0j1
  · exact n4984_0_0j2
  · exact n4984_0_0j3
  · exact n4984_0_0j4
  · exact n4984_0_0j5
  · exact n4984_0_0j6
  · exact n4984_0_0j7
  · exact n4984_0_0j8
  · exact n4984_0_0j9
  · exact n4984_0_0j10
private theorem n4985_0_0j0 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t0
private theorem n4985_0_0j1 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t1
private theorem n4985_0_0j2 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t2
private theorem n4985_0_0j3 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t3
private theorem n4985_0_0j5 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t5
private theorem n4985_0_0j6 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4985_0_0v (fun _ => activeSpan128) n4985_0_0t6
private theorem n4985_0_0j7 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t7
private theorem n4985_0_0j8 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t8
private theorem n4985_0_0j9 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4985_0_0v (by simp) n4985_0_0t9
private theorem n4985_0_0j4 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4985_valid endpointValue4986_valid endpointPass4985_4
private theorem n4985_0_0j10 : SpanFeatureComponent (atomOwner ⟨4985,by decide⟩) 128 (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4985_valid endpointValue4986_valid endpointPass4985_10
theorem atomReplay4985 : Numerics.SpanFeatureBounds (atomOwner ⟨4985,by decide⟩) (atomSpan ⟨4985,by decide⟩) (atomLeft ⟨4985,by decide⟩) (atomRight ⟨4985,by decide⟩) := by
  have hs : atomSpan ⟨4985,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4985,by decide⟩ = (⟨3627736183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4985,by decide⟩ = (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4985_0_0j0
  · exact n4985_0_0j1
  · exact n4985_0_0j2
  · exact n4985_0_0j3
  · exact n4985_0_0j4
  · exact n4985_0_0j5
  · exact n4985_0_0j6
  · exact n4985_0_0j7
  · exact n4985_0_0j8
  · exact n4985_0_0j9
  · exact n4985_0_0j10
private theorem n4986_0_0j0 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t0
private theorem n4986_0_0j1 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t1
private theorem n4986_0_0j2 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t2
private theorem n4986_0_0j3 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t3
private theorem n4986_0_0j5 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t5
private theorem n4986_0_0j6 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4986_0_0v (fun _ => activeSpan128) n4986_0_0t6
private theorem n4986_0_0j7 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t7
private theorem n4986_0_0j8 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t8
private theorem n4986_0_0j9 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4986_0_0v (by simp) n4986_0_0t9
private theorem n4986_0_0j4 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4986_valid endpointValue4987_valid endpointPass4986_4
private theorem n4986_0_0j10 : SpanFeatureComponent (atomOwner ⟨4986,by decide⟩) 128 (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) (⟨16795441,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4986_valid endpointValue4987_valid endpointPass4986_10
theorem atomReplay4986 : Numerics.SpanFeatureBounds (atomOwner ⟨4986,by decide⟩) (atomSpan ⟨4986,by decide⟩) (atomLeft ⟨4986,by decide⟩) (atomRight ⟨4986,by decide⟩) := by
  have hs : atomSpan ⟨4986,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4986,by decide⟩ = (⟨29022205141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4986,by decide⟩ = (⟨16795441,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4986_0_0j0
  · exact n4986_0_0j1
  · exact n4986_0_0j2
  · exact n4986_0_0j3
  · exact n4986_0_0j4
  · exact n4986_0_0j5
  · exact n4986_0_0j6
  · exact n4986_0_0j7
  · exact n4986_0_0j8
  · exact n4986_0_0j9
  · exact n4986_0_0j10
private theorem n4987_0_0j0 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t0
private theorem n4987_0_0j1 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t1
private theorem n4987_0_0j2 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t2
private theorem n4987_0_0j3 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t3
private theorem n4987_0_0j5 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t5
private theorem n4987_0_0j6 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4987_0_0v (fun _ => activeSpan128) n4987_0_0t6
private theorem n4987_0_0j7 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t7
private theorem n4987_0_0j8 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t8
private theorem n4987_0_0j9 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4987_0_0v (by simp) n4987_0_0t9
private theorem n4987_0_0j4 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4987_valid endpointValue4988_valid endpointPass4987_4
private theorem n4987_0_0j10 : SpanFeatureComponent (atomOwner ⟨4987,by decide⟩) 128 (⟨16795441,26214400,by decide,by decide⟩ : ℚ) (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4987_valid endpointValue4988_valid endpointPass4987_10
theorem atomReplay4987 : Numerics.SpanFeatureBounds (atomOwner ⟨4987,by decide⟩) (atomSpan ⟨4987,by decide⟩) (atomLeft ⟨4987,by decide⟩) (atomRight ⟨4987,by decide⟩) := by
  have hs : atomSpan ⟨4987,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4987,by decide⟩ = (⟨16795441,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4987,by decide⟩ = (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4987_0_0j0
  · exact n4987_0_0j1
  · exact n4987_0_0j2
  · exact n4987_0_0j3
  · exact n4987_0_0j4
  · exact n4987_0_0j5
  · exact n4987_0_0j6
  · exact n4987_0_0j7
  · exact n4987_0_0j8
  · exact n4987_0_0j9
  · exact n4987_0_0j10
private theorem n4988_0_0j0 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t0
private theorem n4988_0_0j1 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t1
private theorem n4988_0_0j2 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t2
private theorem n4988_0_0j3 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t3
private theorem n4988_0_0j5 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t5
private theorem n4988_0_0j6 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4988_0_0v (fun _ => activeSpan128) n4988_0_0t6
private theorem n4988_0_0j7 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t7
private theorem n4988_0_0j8 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t8
private theorem n4988_0_0j9 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4988_0_0v (by simp) n4988_0_0t9
private theorem n4988_0_0j4 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4988_valid endpointValue4989_valid endpointPass4988_4
private theorem n4988_0_0j10 : SpanFeatureComponent (atomOwner ⟨4988,by decide⟩) 128 (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4988_valid endpointValue4989_valid endpointPass4988_10
theorem atomReplay4988 : Numerics.SpanFeatureBounds (atomOwner ⟨4988,by decide⟩) (atomSpan ⟨4988,by decide⟩) (atomLeft ⟨4988,by decide⟩) (atomRight ⟨4988,by decide⟩) := by
  have hs : atomSpan ⟨4988,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4988,by decide⟩ = (⟨29022840179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4988,by decide⟩ = (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4988_0_0j0
  · exact n4988_0_0j1
  · exact n4988_0_0j2
  · exact n4988_0_0j3
  · exact n4988_0_0j4
  · exact n4988_0_0j5
  · exact n4988_0_0j6
  · exact n4988_0_0j7
  · exact n4988_0_0j8
  · exact n4988_0_0j9
  · exact n4988_0_0j10
private theorem n4989_0_0j0 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t0
private theorem n4989_0_0j1 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t1
private theorem n4989_0_0j2 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t2
private theorem n4989_0_0j3 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t3
private theorem n4989_0_0j5 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t5
private theorem n4989_0_0j6 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4989_0_0v (fun _ => activeSpan128) n4989_0_0t6
private theorem n4989_0_0j7 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t7
private theorem n4989_0_0j8 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t8
private theorem n4989_0_0j9 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4989_0_0v (by simp) n4989_0_0t9
private theorem n4989_0_0j4 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4989_valid endpointValue4990_valid endpointPass4989_4
private theorem n4989_0_0j10 : SpanFeatureComponent (atomOwner ⟨4989,by decide⟩) 128 (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4989_valid endpointValue4990_valid endpointPass4989_10
theorem atomReplay4989 : Numerics.SpanFeatureBounds (atomOwner ⟨4989,by decide⟩) (atomSpan ⟨4989,by decide⟩) (atomLeft ⟨4989,by decide⟩) (atomRight ⟨4989,by decide⟩) := by
  have hs : atomSpan ⟨4989,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4989,by decide⟩ = (⟨3627894941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4989,by decide⟩ = (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4989_0_0j0
  · exact n4989_0_0j1
  · exact n4989_0_0j2
  · exact n4989_0_0j3
  · exact n4989_0_0j4
  · exact n4989_0_0j5
  · exact n4989_0_0j6
  · exact n4989_0_0j7
  · exact n4989_0_0j8
  · exact n4989_0_0j9
  · exact n4989_0_0j10
private theorem n4990_0_0j0 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t0
private theorem n4990_0_0j1 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t1
private theorem n4990_0_0j2 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t2
private theorem n4990_0_0j3 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t3
private theorem n4990_0_0j5 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t5
private theorem n4990_0_0j6 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4990_0_0v (fun _ => activeSpan128) n4990_0_0t6
private theorem n4990_0_0j7 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t7
private theorem n4990_0_0j8 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t8
private theorem n4990_0_0j9 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4990_0_0v (by simp) n4990_0_0t9
private theorem n4990_0_0j4 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4990_valid endpointValue4991_valid endpointPass4990_4
private theorem n4990_0_0j10 : SpanFeatureComponent (atomOwner ⟨4990,by decide⟩) 128 (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) (⟨56687113,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4990_valid endpointValue4991_valid endpointPass4990_10
theorem atomReplay4990 : Numerics.SpanFeatureBounds (atomOwner ⟨4990,by decide⟩) (atomSpan ⟨4990,by decide⟩) (atomLeft ⟨4990,by decide⟩) (atomRight ⟨4990,by decide⟩) := by
  have hs : atomSpan ⟨4990,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4990,by decide⟩ = (⟨1074943707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4990,by decide⟩ = (⟨56687113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4990_0_0j0
  · exact n4990_0_0j1
  · exact n4990_0_0j2
  · exact n4990_0_0j3
  · exact n4990_0_0j4
  · exact n4990_0_0j5
  · exact n4990_0_0j6
  · exact n4990_0_0j7
  · exact n4990_0_0j8
  · exact n4990_0_0j9
  · exact n4990_0_0j10
private theorem n4991_0_0j0 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t0
private theorem n4991_0_0j1 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t1
private theorem n4991_0_0j2 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t2
private theorem n4991_0_0j3 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t3
private theorem n4991_0_0j5 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t5
private theorem n4991_0_0j6 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4991_0_0v (fun _ => activeSpan128) n4991_0_0t6
private theorem n4991_0_0j7 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t7
private theorem n4991_0_0j8 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t8
private theorem n4991_0_0j9 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4991_0_0v (by simp) n4991_0_0t9
private theorem n4991_0_0j4 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4991_valid endpointValue4992_valid endpointPass4991_4
private theorem n4991_0_0j10 : SpanFeatureComponent (atomOwner ⟨4991,by decide⟩) 128 (⟨56687113,88473600,by decide,by decide⟩ : ℚ) (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4991_valid endpointValue4992_valid endpointPass4991_10
theorem atomReplay4991 : Numerics.SpanFeatureBounds (atomOwner ⟨4991,by decide⟩) (atomSpan ⟨4991,by decide⟩) (atomLeft ⟨4991,by decide⟩) (atomRight ⟨4991,by decide⟩) := by
  have hs : atomSpan ⟨4991,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4991,by decide⟩ = (⟨56687113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4991,by decide⟩ = (⟨29024124823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4991_0_0j0
  · exact n4991_0_0j1
  · exact n4991_0_0j2
  · exact n4991_0_0j3
  · exact n4991_0_0j4
  · exact n4991_0_0j5
  · exact n4991_0_0j6
  · exact n4991_0_0j7
  · exact n4991_0_0j8
  · exact n4991_0_0j9
  · exact n4991_0_0j10

theorem replayPart155 : CoversIndices AtomReplayed 4960 4992 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4960 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4960
  · intro h
    exact atomReplay4961
  · intro h
    exact atomReplay4962
  · intro h
    exact atomReplay4963
  · intro h
    exact atomReplay4964
  · intro h
    exact atomReplay4965
  · intro h
    exact atomReplay4966
  · intro h
    exact atomReplay4967
  · intro h
    exact atomReplay4968
  · intro h
    exact atomReplay4969
  · intro h
    exact atomReplay4970
  · intro h
    exact atomReplay4971
  · intro h
    exact atomReplay4972
  · intro h
    exact atomReplay4973
  · intro h
    exact atomReplay4974
  · intro h
    exact atomReplay4975
  · intro h
    exact atomReplay4976
  · intro h
    exact atomReplay4977
  · intro h
    exact atomReplay4978
  · intro h
    exact atomReplay4979
  · intro h
    exact atomReplay4980
  · intro h
    exact atomReplay4981
  · intro h
    exact atomReplay4982
  · intro h
    exact atomReplay4983
  · intro h
    exact atomReplay4984
  · intro h
    exact atomReplay4985
  · intro h
    exact atomReplay4986
  · intro h
    exact atomReplay4987
  · intro h
    exact atomReplay4988
  · intro h
    exact atomReplay4989
  · intro h
    exact atomReplay4990
  · intro h
    exact atomReplay4991
end Frankl.CertificateFeature
