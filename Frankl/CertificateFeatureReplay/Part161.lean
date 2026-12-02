import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part161
import Frankl.CertificateFeatureReplay.Part159
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5152_0_0j0 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t0
private theorem n5152_0_0j1 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t1
private theorem n5152_0_0j2 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t2
private theorem n5152_0_0j3 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t3
private theorem n5152_0_0j5 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t5
private theorem n5152_0_0j6 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5152_0_0v (fun _ => activeSpan128) n5152_0_0t6
private theorem n5152_0_0j7 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t7
private theorem n5152_0_0j8 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t8
private theorem n5152_0_0j9 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5152_0_0v (by simp) n5152_0_0t9
private theorem n5152_0_0j4 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5152_valid endpointValue5153_valid endpointPass5152_4
private theorem n5152_0_0j10 : SpanFeatureComponent (atomOwner ⟨5152,by decide⟩) 128 (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5152_valid endpointValue5153_valid endpointPass5152_10
theorem atomReplay5152 : Numerics.SpanFeatureBounds (atomOwner ⟨5152,by decide⟩) (atomSpan ⟨5152,by decide⟩) (atomLeft ⟨5152,by decide⟩) (atomRight ⟨5152,by decide⟩) := by
  have hs : atomSpan ⟨5152,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5152,by decide⟩ = (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5152,by decide⟩ = (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5152_0_0j0
  · exact n5152_0_0j1
  · exact n5152_0_0j2
  · exact n5152_0_0j3
  · exact n5152_0_0j4
  · exact n5152_0_0j5
  · exact n5152_0_0j6
  · exact n5152_0_0j7
  · exact n5152_0_0j8
  · exact n5152_0_0j9
  · exact n5152_0_0j10
private theorem n5153_0_0j0 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t0
private theorem n5153_0_0j1 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t1
private theorem n5153_0_0j2 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t2
private theorem n5153_0_0j3 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t3
private theorem n5153_0_0j5 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t5
private theorem n5153_0_0j6 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5153_0_0v (fun _ => activeSpan128) n5153_0_0t6
private theorem n5153_0_0j7 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t7
private theorem n5153_0_0j8 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t8
private theorem n5153_0_0j9 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5153_0_0v (by simp) n5153_0_0t9
private theorem n5153_0_0j4 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5153_valid endpointValue5154_valid endpointPass5153_4
private theorem n5153_0_0j10 : SpanFeatureComponent (atomOwner ⟨5153,by decide⟩) 128 (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5153_valid endpointValue5154_valid endpointPass5153_10
theorem atomReplay5153 : Numerics.SpanFeatureBounds (atomOwner ⟨5153,by decide⟩) (atomSpan ⟨5153,by decide⟩) (atomLeft ⟨5153,by decide⟩) (atomRight ⟨5153,by decide⟩) := by
  have hs : atomSpan ⟨5153,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5153,by decide⟩ = (⟨3635940043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5153,by decide⟩ = (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5153_0_0j0
  · exact n5153_0_0j1
  · exact n5153_0_0j2
  · exact n5153_0_0j3
  · exact n5153_0_0j4
  · exact n5153_0_0j5
  · exact n5153_0_0j6
  · exact n5153_0_0j7
  · exact n5153_0_0j8
  · exact n5153_0_0j9
  · exact n5153_0_0j10
private theorem n5154_0_0j0 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t0
private theorem n5154_0_0j1 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t1
private theorem n5154_0_0j2 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t2
private theorem n5154_0_0j3 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t3
private theorem n5154_0_0j5 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t5
private theorem n5154_0_0j6 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5154_0_0v (fun _ => activeSpan128) n5154_0_0t6
private theorem n5154_0_0j7 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t7
private theorem n5154_0_0j8 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t8
private theorem n5154_0_0j9 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5154_0_0v (by simp) n5154_0_0t9
private theorem n5154_0_0j4 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5154_valid endpointValue5155_valid endpointPass5154_4
private theorem n5154_0_0j10 : SpanFeatureComponent (atomOwner ⟨5154,by decide⟩) 128 (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) (⟨16833563,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5154_valid endpointValue5155_valid endpointPass5154_10
theorem atomReplay5154 : Numerics.SpanFeatureBounds (atomOwner ⟨5154,by decide⟩) (atomSpan ⟨5154,by decide⟩) (atomLeft ⟨5154,by decide⟩) (atomRight ⟨5154,by decide⟩) := by
  have hs : atomSpan ⟨5154,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5154,by decide⟩ = (⟨29087958493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5154,by decide⟩ = (⟨16833563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5154_0_0j0
  · exact n5154_0_0j1
  · exact n5154_0_0j2
  · exact n5154_0_0j3
  · exact n5154_0_0j4
  · exact n5154_0_0j5
  · exact n5154_0_0j6
  · exact n5154_0_0j7
  · exact n5154_0_0j8
  · exact n5154_0_0j9
  · exact n5154_0_0j10
private theorem n5155_0_0j0 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t0
private theorem n5155_0_0j1 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t1
private theorem n5155_0_0j2 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t2
private theorem n5155_0_0j3 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t3
private theorem n5155_0_0j5 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t5
private theorem n5155_0_0j6 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5155_0_0v (fun _ => activeSpan128) n5155_0_0t6
private theorem n5155_0_0j7 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t7
private theorem n5155_0_0j8 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t8
private theorem n5155_0_0j9 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5155_0_0v (by simp) n5155_0_0t9
private theorem n5155_0_0j4 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5155_valid endpointValue5156_valid endpointPass5155_4
private theorem n5155_0_0j10 : SpanFeatureComponent (atomOwner ⟨5155,by decide⟩) 128 (⟨16833563,26214400,by decide,by decide⟩ : ℚ) (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5155_valid endpointValue5156_valid endpointPass5155_10
theorem atomReplay5155 : Numerics.SpanFeatureBounds (atomOwner ⟨5155,by decide⟩) (atomSpan ⟨5155,by decide⟩) (atomLeft ⟨5155,by decide⟩) (atomRight ⟨5155,by decide⟩) := by
  have hs : atomSpan ⟨5155,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5155,by decide⟩ = (⟨16833563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5155,by decide⟩ = (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5155_0_0j0
  · exact n5155_0_0j1
  · exact n5155_0_0j2
  · exact n5155_0_0j3
  · exact n5155_0_0j4
  · exact n5155_0_0j5
  · exact n5155_0_0j6
  · exact n5155_0_0j7
  · exact n5155_0_0j8
  · exact n5155_0_0j9
  · exact n5155_0_0j10
private theorem n5156_0_0j0 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t0
private theorem n5156_0_0j1 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t1
private theorem n5156_0_0j2 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t2
private theorem n5156_0_0j3 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t3
private theorem n5156_0_0j5 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t5
private theorem n5156_0_0j6 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5156_0_0v (fun _ => activeSpan128) n5156_0_0t6
private theorem n5156_0_0j7 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t7
private theorem n5156_0_0j8 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t8
private theorem n5156_0_0j9 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5156_0_0v (by simp) n5156_0_0t9
private theorem n5156_0_0j4 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5156_valid endpointValue5157_valid endpointPass5156_4
private theorem n5156_0_0j10 : SpanFeatureComponent (atomOwner ⟨5156,by decide⟩) 128 (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5156_valid endpointValue5157_valid endpointPass5156_10
theorem atomReplay5156 : Numerics.SpanFeatureBounds (atomOwner ⟨5156,by decide⟩) (atomSpan ⟨5156,by decide⟩) (atomLeft ⟨5156,by decide⟩) (atomRight ⟨5156,by decide⟩) := by
  have hs : atomSpan ⟨5156,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5156,by decide⟩ = (⟨29088835451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5156,by decide⟩ = (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5156_0_0j0
  · exact n5156_0_0j1
  · exact n5156_0_0j2
  · exact n5156_0_0j3
  · exact n5156_0_0j4
  · exact n5156_0_0j5
  · exact n5156_0_0j6
  · exact n5156_0_0j7
  · exact n5156_0_0j8
  · exact n5156_0_0j9
  · exact n5156_0_0j10
private theorem n5157_0_0j0 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t0
private theorem n5157_0_0j1 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t1
private theorem n5157_0_0j2 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t2
private theorem n5157_0_0j3 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t3
private theorem n5157_0_0j5 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t5
private theorem n5157_0_0j6 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5157_0_0v (fun _ => activeSpan128) n5157_0_0t6
private theorem n5157_0_0j7 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t7
private theorem n5157_0_0j8 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t8
private theorem n5157_0_0j9 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5157_0_0v (by simp) n5157_0_0t9
private theorem n5157_0_0j4 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5157_valid endpointValue5158_valid endpointPass5157_4
private theorem n5157_0_0j10 : SpanFeatureComponent (atomOwner ⟨5157,by decide⟩) 128 (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5157_valid endpointValue5158_valid endpointPass5157_10
theorem atomReplay5157 : Numerics.SpanFeatureBounds (atomOwner ⟨5157,by decide⟩) (atomSpan ⟨5157,by decide⟩) (atomLeft ⟨5157,by decide⟩) (atomRight ⟨5157,by decide⟩) := by
  have hs : atomSpan ⟨5157,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5157,by decide⟩ = (⟨3636159281,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5157,by decide⟩ = (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5157_0_0j0
  · exact n5157_0_0j1
  · exact n5157_0_0j2
  · exact n5157_0_0j3
  · exact n5157_0_0j4
  · exact n5157_0_0j5
  · exact n5157_0_0j6
  · exact n5157_0_0j7
  · exact n5157_0_0j8
  · exact n5157_0_0j9
  · exact n5157_0_0j10
private theorem n5158_0_0j0 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t0
private theorem n5158_0_0j1 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t1
private theorem n5158_0_0j2 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t2
private theorem n5158_0_0j3 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t3
private theorem n5158_0_0j5 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t5
private theorem n5158_0_0j6 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5158_0_0v (fun _ => activeSpan128) n5158_0_0t6
private theorem n5158_0_0j7 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t7
private theorem n5158_0_0j8 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t8
private theorem n5158_0_0j9 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5158_0_0v (by simp) n5158_0_0t9
private theorem n5158_0_0j4 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5158_valid endpointValue5159_valid endpointPass5158_4
private theorem n5158_0_0j10 : SpanFeatureComponent (atomOwner ⟨5158,by decide⟩) 128 (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) (⟨887761,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5158_valid endpointValue5159_valid endpointPass5158_10
theorem atomReplay5158 : Numerics.SpanFeatureBounds (atomOwner ⟨5158,by decide⟩) (atomSpan ⟨5158,by decide⟩) (atomLeft ⟨5158,by decide⟩) (atomRight ⟨5158,by decide⟩) := by
  have hs : atomSpan ⟨5158,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5158,by decide⟩ = (⟨1077396787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5158,by decide⟩ = (⟨887761,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5158_0_0j0
  · exact n5158_0_0j1
  · exact n5158_0_0j2
  · exact n5158_0_0j3
  · exact n5158_0_0j4
  · exact n5158_0_0j5
  · exact n5158_0_0j6
  · exact n5158_0_0j7
  · exact n5158_0_0j8
  · exact n5158_0_0j9
  · exact n5158_0_0j10
private theorem n5159_0_0j0 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t0
private theorem n5159_0_0j1 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t1
private theorem n5159_0_0j2 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t2
private theorem n5159_0_0j3 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t3
private theorem n5159_0_0j5 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t5
private theorem n5159_0_0j6 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5159_0_0v (fun _ => activeSpan128) n5159_0_0t6
private theorem n5159_0_0j7 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t7
private theorem n5159_0_0j8 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t8
private theorem n5159_0_0j9 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5159_0_0v (by simp) n5159_0_0t9
private theorem n5159_0_0j4 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5159_valid endpointValue5160_valid endpointPass5159_4
private theorem n5159_0_0j10 : SpanFeatureComponent (atomOwner ⟨5159,by decide⟩) 128 (⟨887761,1382400,by decide,by decide⟩ : ℚ) (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5159_valid endpointValue5160_valid endpointPass5159_10
theorem atomReplay5159 : Numerics.SpanFeatureBounds (atomOwner ⟨5159,by decide⟩) (atomSpan ⟨5159,by decide⟩) (atomLeft ⟨5159,by decide⟩) (atomRight ⟨5159,by decide⟩) := by
  have hs : atomSpan ⟨5159,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5159,by decide⟩ = (⟨887761,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5159,by decide⟩ = (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5159_0_0j0
  · exact n5159_0_0j1
  · exact n5159_0_0j2
  · exact n5159_0_0j3
  · exact n5159_0_0j4
  · exact n5159_0_0j5
  · exact n5159_0_0j6
  · exact n5159_0_0j7
  · exact n5159_0_0j8
  · exact n5159_0_0j9
  · exact n5159_0_0j10
private theorem n5160_0_0j0 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t0
private theorem n5160_0_0j1 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t1
private theorem n5160_0_0j2 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t2
private theorem n5160_0_0j3 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t3
private theorem n5160_0_0j5 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t5
private theorem n5160_0_0j6 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5160_0_0v (fun _ => activeSpan128) n5160_0_0t6
private theorem n5160_0_0j7 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t7
private theorem n5160_0_0j8 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t8
private theorem n5160_0_0j9 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5160_0_0v (by simp) n5160_0_0t9
private theorem n5160_0_0j4 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5160_valid endpointValue5161_valid endpointPass5160_4
private theorem n5160_0_0j10 : SpanFeatureComponent (atomOwner ⟨5160,by decide⟩) 128 (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) (⟨134680701,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5160_valid endpointValue5161_valid endpointPass5160_10
theorem atomReplay5160 : Numerics.SpanFeatureBounds (atomOwner ⟨5160,by decide⟩) (atomSpan ⟨5160,by decide⟩) (atomLeft ⟨5160,by decide⟩) (atomRight ⟨5160,by decide⟩) := by
  have hs : atomSpan ⟨5160,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5160,by decide⟩ = (⟨29090591839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5160,by decide⟩ = (⟨134680701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5160_0_0j0
  · exact n5160_0_0j1
  · exact n5160_0_0j2
  · exact n5160_0_0j3
  · exact n5160_0_0j4
  · exact n5160_0_0j5
  · exact n5160_0_0j6
  · exact n5160_0_0j7
  · exact n5160_0_0j8
  · exact n5160_0_0j9
  · exact n5160_0_0j10
private theorem n5161_0_0j0 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t0
private theorem n5161_0_0j1 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t1
private theorem n5161_0_0j2 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t2
private theorem n5161_0_0j3 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t3
private theorem n5161_0_0j5 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t5
private theorem n5161_0_0j6 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5161_0_0v (fun _ => activeSpan128) n5161_0_0t6
private theorem n5161_0_0j7 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t7
private theorem n5161_0_0j8 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t8
private theorem n5161_0_0j9 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5161_0_0v (by simp) n5161_0_0t9
private theorem n5161_0_0j4 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5161_valid endpointValue5162_valid endpointPass5161_4
private theorem n5161_0_0j10 : SpanFeatureComponent (atomOwner ⟨5161,by decide⟩) 128 (⟨134680701,209715200,by decide,by decide⟩ : ℚ) (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5161_valid endpointValue5162_valid endpointPass5161_10
theorem atomReplay5161 : Numerics.SpanFeatureBounds (atomOwner ⟨5161,by decide⟩) (atomSpan ⟨5161,by decide⟩) (atomLeft ⟨5161,by decide⟩) (atomRight ⟨5161,by decide⟩) := by
  have hs : atomSpan ⟨5161,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5161,by decide⟩ = (⟨134680701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5161,by decide⟩ = (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5161_0_0j0
  · exact n5161_0_0j1
  · exact n5161_0_0j2
  · exact n5161_0_0j3
  · exact n5161_0_0j4
  · exact n5161_0_0j5
  · exact n5161_0_0j6
  · exact n5161_0_0j7
  · exact n5161_0_0j8
  · exact n5161_0_0j9
  · exact n5161_0_0j10
private theorem n5162_0_0j0 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t0
private theorem n5162_0_0j1 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t1
private theorem n5162_0_0j2 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t2
private theorem n5162_0_0j3 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t3
private theorem n5162_0_0j5 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t5
private theorem n5162_0_0j6 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5162_0_0v (fun _ => activeSpan128) n5162_0_0t6
private theorem n5162_0_0j7 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t7
private theorem n5162_0_0j8 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t8
private theorem n5162_0_0j9 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5162_0_0v (by simp) n5162_0_0t9
private theorem n5162_0_0j4 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5162_valid endpointValue5163_valid endpointPass5162_4
private theorem n5162_0_0j10 : SpanFeatureComponent (atomOwner ⟨5162,by decide⟩) 128 (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) (⟨454561111,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5162_valid endpointValue5163_valid endpointPass5162_10
theorem atomReplay5162 : Numerics.SpanFeatureBounds (atomOwner ⟨5162,by decide⟩) (atomSpan ⟨5162,by decide⟩) (atomLeft ⟨5162,by decide⟩) (atomRight ⟨5162,by decide⟩) := by
  have hs : atomSpan ⟨5162,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5162,by decide⟩ = (⟨29091471173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5162,by decide⟩ = (⟨454561111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5162_0_0j0
  · exact n5162_0_0j1
  · exact n5162_0_0j2
  · exact n5162_0_0j3
  · exact n5162_0_0j4
  · exact n5162_0_0j5
  · exact n5162_0_0j6
  · exact n5162_0_0j7
  · exact n5162_0_0j8
  · exact n5162_0_0j9
  · exact n5162_0_0j10
private theorem n5163_0_0j0 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t0
private theorem n5163_0_0j1 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t1
private theorem n5163_0_0j2 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t2
private theorem n5163_0_0j3 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t3
private theorem n5163_0_0j5 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t5
private theorem n5163_0_0j6 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5163_0_0v (fun _ => activeSpan128) n5163_0_0t6
private theorem n5163_0_0j7 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t7
private theorem n5163_0_0j8 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t8
private theorem n5163_0_0j9 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5163_0_0v (by simp) n5163_0_0t9
private theorem n5163_0_0j4 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5163_valid endpointValue5164_valid endpointPass5163_4
private theorem n5163_0_0j10 : SpanFeatureComponent (atomOwner ⟨5163,by decide⟩) 128 (⟨454561111,707788800,by decide,by decide⟩ : ℚ) (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5163_valid endpointValue5164_valid endpointPass5163_10
theorem atomReplay5163 : Numerics.SpanFeatureBounds (atomOwner ⟨5163,by decide⟩) (atomSpan ⟨5163,by decide⟩) (atomLeft ⟨5163,by decide⟩) (atomRight ⟨5163,by decide⟩) := by
  have hs : atomSpan ⟨5163,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5163,by decide⟩ = (⟨454561111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5163,by decide⟩ = (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5163_0_0j0
  · exact n5163_0_0j1
  · exact n5163_0_0j2
  · exact n5163_0_0j3
  · exact n5163_0_0j4
  · exact n5163_0_0j5
  · exact n5163_0_0j6
  · exact n5163_0_0j7
  · exact n5163_0_0j8
  · exact n5163_0_0j9
  · exact n5163_0_0j10
private theorem n5164_0_0j0 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t0
private theorem n5164_0_0j1 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t1
private theorem n5164_0_0j2 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t2
private theorem n5164_0_0j3 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t3
private theorem n5164_0_0j5 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t5
private theorem n5164_0_0j6 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5164_0_0v (fun _ => activeSpan128) n5164_0_0t6
private theorem n5164_0_0j7 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t7
private theorem n5164_0_0j8 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t8
private theorem n5164_0_0j9 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5164_0_0v (by simp) n5164_0_0t9
private theorem n5164_0_0j4 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5164_valid endpointValue5165_valid endpointPass5164_4
private theorem n5164_0_0j10 : SpanFeatureComponent (atomOwner ⟨5164,by decide⟩) 128 (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5164_valid endpointValue5165_valid endpointPass5164_10
theorem atomReplay5164 : Numerics.SpanFeatureBounds (atomOwner ⟨5164,by decide⟩) (atomSpan ⟨5164,by decide⟩) (atomLeft ⟨5164,by decide⟩) (atomRight ⟨5164,by decide⟩) := by
  have hs : atomSpan ⟨5164,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5164,by decide⟩ = (⟨1077494489,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5164,by decide⟩ = (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5164_0_0j0
  · exact n5164_0_0j1
  · exact n5164_0_0j2
  · exact n5164_0_0j3
  · exact n5164_0_0j4
  · exact n5164_0_0j5
  · exact n5164_0_0j6
  · exact n5164_0_0j7
  · exact n5164_0_0j8
  · exact n5164_0_0j9
  · exact n5164_0_0j10
private theorem n5165_0_0j0 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t0
private theorem n5165_0_0j1 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t1
private theorem n5165_0_0j2 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t2
private theorem n5165_0_0j3 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t3
private theorem n5165_0_0j5 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t5
private theorem n5165_0_0j6 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5165_0_0v (fun _ => activeSpan128) n5165_0_0t6
private theorem n5165_0_0j7 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t7
private theorem n5165_0_0j8 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t8
private theorem n5165_0_0j9 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5165_0_0v (by simp) n5165_0_0t9
private theorem n5165_0_0j4 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5165_valid endpointValue5166_valid endpointPass5165_4
private theorem n5165_0_0j10 : SpanFeatureComponent (atomOwner ⟨5165,by decide⟩) 128 (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5165_valid endpointValue5166_valid endpointPass5165_10
theorem atomReplay5165 : Numerics.SpanFeatureBounds (atomOwner ⟨5165,by decide⟩) (atomSpan ⟨5165,by decide⟩) (atomLeft ⟨5165,by decide⟩) (atomRight ⟨5165,by decide⟩) := by
  have hs : atomSpan ⟨5165,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5165,by decide⟩ = (⟨3636598933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5165,by decide⟩ = (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5165_0_0j0
  · exact n5165_0_0j1
  · exact n5165_0_0j2
  · exact n5165_0_0j3
  · exact n5165_0_0j4
  · exact n5165_0_0j5
  · exact n5165_0_0j6
  · exact n5165_0_0j7
  · exact n5165_0_0j8
  · exact n5165_0_0j9
  · exact n5165_0_0j10
private theorem n5166_0_0j0 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t0
private theorem n5166_0_0j1 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t1
private theorem n5166_0_0j2 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t2
private theorem n5166_0_0j3 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t3
private theorem n5166_0_0j5 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t5
private theorem n5166_0_0j6 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5166_0_0v (fun _ => activeSpan128) n5166_0_0t6
private theorem n5166_0_0j7 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t7
private theorem n5166_0_0j8 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t8
private theorem n5166_0_0j9 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5166_0_0v (by simp) n5166_0_0t9
private theorem n5166_0_0j4 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5166_valid endpointValue5167_valid endpointPass5166_4
private theorem n5166_0_0j10 : SpanFeatureComponent (atomOwner ⟨5166,by decide⟩) 128 (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) (⟨2104577,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5166_valid endpointValue5167_valid endpointPass5166_10
theorem atomReplay5166 : Numerics.SpanFeatureBounds (atomOwner ⟨5166,by decide⟩) (atomSpan ⟨5166,by decide⟩) (atomLeft ⟨5166,by decide⟩) (atomRight ⟨5166,by decide⟩) := by
  have hs : atomSpan ⟨5166,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5166,by decide⟩ = (⟨29093231881,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5166,by decide⟩ = (⟨2104577,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5166_0_0j0
  · exact n5166_0_0j1
  · exact n5166_0_0j2
  · exact n5166_0_0j3
  · exact n5166_0_0j4
  · exact n5166_0_0j5
  · exact n5166_0_0j6
  · exact n5166_0_0j7
  · exact n5166_0_0j8
  · exact n5166_0_0j9
  · exact n5166_0_0j10
private theorem n5167_0_0j0 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t0
private theorem n5167_0_0j1 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t1
private theorem n5167_0_0j2 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t2
private theorem n5167_0_0j3 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t3
private theorem n5167_0_0j5 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t5
private theorem n5167_0_0j6 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5167_0_0v (fun _ => activeSpan128) n5167_0_0t6
private theorem n5167_0_0j7 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t7
private theorem n5167_0_0j8 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t8
private theorem n5167_0_0j9 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5167_0_0v (by simp) n5167_0_0t9
private theorem n5167_0_0j4 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5167_valid endpointValue5168_valid endpointPass5167_4
private theorem n5167_0_0j10 : SpanFeatureComponent (atomOwner ⟨5167,by decide⟩) 128 (⟨2104577,3276800,by decide,by decide⟩ : ℚ) (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5167_valid endpointValue5168_valid endpointPass5167_10
theorem atomReplay5167 : Numerics.SpanFeatureBounds (atomOwner ⟨5167,by decide⟩) (atomSpan ⟨5167,by decide⟩) (atomLeft ⟨5167,by decide⟩) (atomRight ⟨5167,by decide⟩) := by
  have hs : atomSpan ⟨5167,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5167,by decide⟩ = (⟨2104577,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5167,by decide⟩ = (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5167_0_0j0
  · exact n5167_0_0j1
  · exact n5167_0_0j2
  · exact n5167_0_0j3
  · exact n5167_0_0j4
  · exact n5167_0_0j5
  · exact n5167_0_0j6
  · exact n5167_0_0j7
  · exact n5167_0_0j8
  · exact n5167_0_0j9
  · exact n5167_0_0j10
private theorem n5168_0_0j0 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t0
private theorem n5168_0_0j1 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t1
private theorem n5168_0_0j2 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t2
private theorem n5168_0_0j3 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t3
private theorem n5168_0_0j5 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t5
private theorem n5168_0_0j6 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5168_0_0v (fun _ => activeSpan128) n5168_0_0t6
private theorem n5168_0_0j7 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t7
private theorem n5168_0_0j8 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t8
private theorem n5168_0_0j9 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5168_0_0v (by simp) n5168_0_0t9
private theorem n5168_0_0j4 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5168_valid endpointValue5169_valid endpointPass5168_4
private theorem n5168_0_0j10 : SpanFeatureComponent (atomOwner ⟨5168,by decide⟩) 128 (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5168_valid endpointValue5169_valid endpointPass5168_10
theorem atomReplay5168 : Numerics.SpanFeatureBounds (atomOwner ⟨5168,by decide⟩) (atomSpan ⟨5168,by decide⟩) (atomLeft ⟨5168,by decide⟩) (atomRight ⟨5168,by decide⟩) := by
  have hs : atomSpan ⟨5168,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5168,by decide⟩ = (⟨29094113159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5168,by decide⟩ = (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5168_0_0j0
  · exact n5168_0_0j1
  · exact n5168_0_0j2
  · exact n5168_0_0j3
  · exact n5168_0_0j4
  · exact n5168_0_0j5
  · exact n5168_0_0j6
  · exact n5168_0_0j7
  · exact n5168_0_0j8
  · exact n5168_0_0j9
  · exact n5168_0_0j10
private theorem n5169_0_0j0 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t0
private theorem n5169_0_0j1 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t1
private theorem n5169_0_0j2 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t2
private theorem n5169_0_0j3 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t3
private theorem n5169_0_0j5 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t5
private theorem n5169_0_0j6 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5169_0_0v (fun _ => activeSpan128) n5169_0_0t6
private theorem n5169_0_0j7 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t7
private theorem n5169_0_0j8 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t8
private theorem n5169_0_0j9 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5169_0_0v (by simp) n5169_0_0t9
private theorem n5169_0_0j4 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5169_valid endpointValue5170_valid endpointPass5169_4
private theorem n5169_0_0j10 : SpanFeatureComponent (atomOwner ⟨5169,by decide⟩) 128 (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5169_valid endpointValue5170_valid endpointPass5169_10
theorem atomReplay5169 : Numerics.SpanFeatureBounds (atomOwner ⟨5169,by decide⟩) (atomSpan ⟨5169,by decide⟩) (atomLeft ⟨5169,by decide⟩) (atomRight ⟨5169,by decide⟩) := by
  have hs : atomSpan ⟨5169,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5169,by decide⟩ = (⟨3636819251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5169,by decide⟩ = (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5169_0_0j0
  · exact n5169_0_0j1
  · exact n5169_0_0j2
  · exact n5169_0_0j3
  · exact n5169_0_0j4
  · exact n5169_0_0j5
  · exact n5169_0_0j6
  · exact n5169_0_0j7
  · exact n5169_0_0j8
  · exact n5169_0_0j9
  · exact n5169_0_0j10
private theorem n5170_0_0j0 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t0
private theorem n5170_0_0j1 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t1
private theorem n5170_0_0j2 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t2
private theorem n5170_0_0j3 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t3
private theorem n5170_0_0j5 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t5
private theorem n5170_0_0j6 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5170_0_0v (fun _ => activeSpan128) n5170_0_0t6
private theorem n5170_0_0j7 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t7
private theorem n5170_0_0j8 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t8
private theorem n5170_0_0j9 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5170_0_0v (by simp) n5170_0_0t9
private theorem n5170_0_0j4 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5170_valid endpointValue5171_valid endpointPass5170_4
private theorem n5170_0_0j10 : SpanFeatureComponent (atomOwner ⟨5170,by decide⟩) 128 (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) (⟨454616189,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5170_valid endpointValue5171_valid endpointPass5170_10
theorem atomReplay5170 : Numerics.SpanFeatureBounds (atomOwner ⟨5170,by decide⟩) (atomSpan ⟨5170,by decide⟩) (atomLeft ⟨5170,by decide⟩) (atomRight ⟨5170,by decide⟩) := by
  have hs : atomSpan ⟨5170,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5170,by decide⟩ = (⟨1077592407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5170,by decide⟩ = (⟨454616189,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5170_0_0j0
  · exact n5170_0_0j1
  · exact n5170_0_0j2
  · exact n5170_0_0j3
  · exact n5170_0_0j4
  · exact n5170_0_0j5
  · exact n5170_0_0j6
  · exact n5170_0_0j7
  · exact n5170_0_0j8
  · exact n5170_0_0j9
  · exact n5170_0_0j10
private theorem n5171_0_0j0 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t0
private theorem n5171_0_0j1 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t1
private theorem n5171_0_0j2 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t2
private theorem n5171_0_0j3 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t3
private theorem n5171_0_0j5 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t5
private theorem n5171_0_0j6 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5171_0_0v (fun _ => activeSpan128) n5171_0_0t6
private theorem n5171_0_0j7 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t7
private theorem n5171_0_0j8 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t8
private theorem n5171_0_0j9 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5171_0_0v (by simp) n5171_0_0t9
private theorem n5171_0_0j4 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5171_valid endpointValue5172_valid endpointPass5171_4
private theorem n5171_0_0j10 : SpanFeatureComponent (atomOwner ⟨5171,by decide⟩) 128 (⟨454616189,707788800,by decide,by decide⟩ : ℚ) (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5171_valid endpointValue5172_valid endpointPass5171_10
theorem atomReplay5171 : Numerics.SpanFeatureBounds (atomOwner ⟨5171,by decide⟩) (atomSpan ⟨5171,by decide⟩) (atomLeft ⟨5171,by decide⟩) (atomRight ⟨5171,by decide⟩) := by
  have hs : atomSpan ⟨5171,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5171,by decide⟩ = (⟨454616189,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5171,by decide⟩ = (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5171_0_0j0
  · exact n5171_0_0j1
  · exact n5171_0_0j2
  · exact n5171_0_0j3
  · exact n5171_0_0j4
  · exact n5171_0_0j5
  · exact n5171_0_0j6
  · exact n5171_0_0j7
  · exact n5171_0_0j8
  · exact n5171_0_0j9
  · exact n5171_0_0j10
private theorem n5172_0_0j0 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t0
private theorem n5172_0_0j1 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t1
private theorem n5172_0_0j2 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t2
private theorem n5172_0_0j3 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t3
private theorem n5172_0_0j5 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t5
private theorem n5172_0_0j6 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5172_0_0v (fun _ => activeSpan128) n5172_0_0t6
private theorem n5172_0_0j7 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t7
private theorem n5172_0_0j8 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t8
private theorem n5172_0_0j9 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5172_0_0v (by simp) n5172_0_0t9
private theorem n5172_0_0j4 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5172_valid endpointValue5173_valid endpointPass5172_4
private theorem n5172_0_0j10 : SpanFeatureComponent (atomOwner ⟨5172,by decide⟩) 128 (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) (⟨134705179,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5172_valid endpointValue5173_valid endpointPass5172_10
theorem atomReplay5172 : Numerics.SpanFeatureBounds (atomOwner ⟨5172,by decide⟩) (atomSpan ⟨5172,by decide⟩) (atomLeft ⟨5172,by decide⟩) (atomRight ⟨5172,by decide⟩) := by
  have hs : atomSpan ⟨5172,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5172,by decide⟩ = (⟨29095877323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5172,by decide⟩ = (⟨134705179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5172_0_0j0
  · exact n5172_0_0j1
  · exact n5172_0_0j2
  · exact n5172_0_0j3
  · exact n5172_0_0j4
  · exact n5172_0_0j5
  · exact n5172_0_0j6
  · exact n5172_0_0j7
  · exact n5172_0_0j8
  · exact n5172_0_0j9
  · exact n5172_0_0j10
private theorem n5173_0_0j0 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t0
private theorem n5173_0_0j1 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t1
private theorem n5173_0_0j2 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t2
private theorem n5173_0_0j3 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t3
private theorem n5173_0_0j5 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t5
private theorem n5173_0_0j6 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5173_0_0v (fun _ => activeSpan128) n5173_0_0t6
private theorem n5173_0_0j7 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t7
private theorem n5173_0_0j8 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t8
private theorem n5173_0_0j9 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5173_0_0v (by simp) n5173_0_0t9
private theorem n5173_0_0j4 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5173_valid endpointValue5174_valid endpointPass5173_4
private theorem n5173_0_0j10 : SpanFeatureComponent (atomOwner ⟨5173,by decide⟩) 128 (⟨134705179,209715200,by decide,by decide⟩ : ℚ) (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5173_valid endpointValue5174_valid endpointPass5173_10
theorem atomReplay5173 : Numerics.SpanFeatureBounds (atomOwner ⟨5173,by decide⟩) (atomSpan ⟨5173,by decide⟩) (atomLeft ⟨5173,by decide⟩) (atomRight ⟨5173,by decide⟩) := by
  have hs : atomSpan ⟨5173,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5173,by decide⟩ = (⟨134705179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5173,by decide⟩ = (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5173_0_0j0
  · exact n5173_0_0j1
  · exact n5173_0_0j2
  · exact n5173_0_0j3
  · exact n5173_0_0j4
  · exact n5173_0_0j5
  · exact n5173_0_0j6
  · exact n5173_0_0j7
  · exact n5173_0_0j8
  · exact n5173_0_0j9
  · exact n5173_0_0j10
private theorem n5174_0_0j0 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t0
private theorem n5174_0_0j1 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t1
private theorem n5174_0_0j2 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t2
private theorem n5174_0_0j3 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t3
private theorem n5174_0_0j5 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t5
private theorem n5174_0_0j6 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5174_0_0v (fun _ => activeSpan128) n5174_0_0t6
private theorem n5174_0_0j7 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t7
private theorem n5174_0_0j8 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t8
private theorem n5174_0_0j9 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5174_0_0v (by simp) n5174_0_0t9
private theorem n5174_0_0j4 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5174_valid endpointValue5175_valid endpointPass5174_4
private theorem n5174_0_0j10 : SpanFeatureComponent (atomOwner ⟨5174,by decide⟩) 128 (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) (⟨7103809,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5174_valid endpointValue5175_valid endpointPass5174_10
theorem atomReplay5174 : Numerics.SpanFeatureBounds (atomOwner ⟨5174,by decide⟩) (atomSpan ⟨5174,by decide⟩) (atomLeft ⟨5174,by decide⟩) (atomRight ⟨5174,by decide⟩) := by
  have hs : atomSpan ⟨5174,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5174,by decide⟩ = (⟨29096760113,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5174,by decide⟩ = (⟨7103809,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5174_0_0j0
  · exact n5174_0_0j1
  · exact n5174_0_0j2
  · exact n5174_0_0j3
  · exact n5174_0_0j4
  · exact n5174_0_0j5
  · exact n5174_0_0j6
  · exact n5174_0_0j7
  · exact n5174_0_0j8
  · exact n5174_0_0j9
  · exact n5174_0_0j10
private theorem n5175_0_0j0 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t0
private theorem n5175_0_0j1 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t1
private theorem n5175_0_0j2 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t2
private theorem n5175_0_0j3 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t3
private theorem n5175_0_0j5 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t5
private theorem n5175_0_0j6 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5175_0_0v (fun _ => activeSpan128) n5175_0_0t6
private theorem n5175_0_0j7 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t7
private theorem n5175_0_0j8 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t8
private theorem n5175_0_0j9 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5175_0_0v (by simp) n5175_0_0t9
private theorem n5175_0_0j4 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5175_valid endpointValue5176_valid endpointPass5175_4
private theorem n5175_0_0j10 : SpanFeatureComponent (atomOwner ⟨5175,by decide⟩) 128 (⟨7103809,11059200,by decide,by decide⟩ : ℚ) (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5175_valid endpointValue5176_valid endpointPass5175_10
theorem atomReplay5175 : Numerics.SpanFeatureBounds (atomOwner ⟨5175,by decide⟩) (atomSpan ⟨5175,by decide⟩) (atomLeft ⟨5175,by decide⟩) (atomRight ⟨5175,by decide⟩) := by
  have hs : atomSpan ⟨5175,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5175,by decide⟩ = (⟨7103809,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5175,by decide⟩ = (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5175_0_0j0
  · exact n5175_0_0j1
  · exact n5175_0_0j2
  · exact n5175_0_0j3
  · exact n5175_0_0j4
  · exact n5175_0_0j5
  · exact n5175_0_0j6
  · exact n5175_0_0j7
  · exact n5175_0_0j8
  · exact n5175_0_0j9
  · exact n5175_0_0j10
private theorem n5176_0_0j0 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t0
private theorem n5176_0_0j1 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t1
private theorem n5176_0_0j2 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t2
private theorem n5176_0_0j3 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t3
private theorem n5176_0_0j5 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t5
private theorem n5176_0_0j6 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5176_0_0v (fun _ => activeSpan128) n5176_0_0t6
private theorem n5176_0_0j7 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t7
private theorem n5176_0_0j8 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t8
private theorem n5176_0_0j9 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5176_0_0v (by simp) n5176_0_0t9
private theorem n5176_0_0j4 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5176_valid endpointValue5177_valid endpointPass5176_4
private theorem n5176_0_0j10 : SpanFeatureComponent (atomOwner ⟨5176,by decide⟩) 128 (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5176_valid endpointValue5177_valid endpointPass5176_10
theorem atomReplay5176 : Numerics.SpanFeatureBounds (atomOwner ⟨5176,by decide⟩) (atomSpan ⟨5176,by decide⟩) (atomLeft ⟨5176,by decide⟩) (atomRight ⟨5176,by decide⟩) := by
  have hs : atomSpan ⟨5176,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5176,by decide⟩ = (⟨1077690493,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5176,by decide⟩ = (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5176_0_0j0
  · exact n5176_0_0j1
  · exact n5176_0_0j2
  · exact n5176_0_0j3
  · exact n5176_0_0j4
  · exact n5176_0_0j5
  · exact n5176_0_0j6
  · exact n5176_0_0j7
  · exact n5176_0_0j8
  · exact n5176_0_0j9
  · exact n5176_0_0j10
private theorem n5177_0_0j0 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t0
private theorem n5177_0_0j1 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t1
private theorem n5177_0_0j2 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t2
private theorem n5177_0_0j3 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t3
private theorem n5177_0_0j5 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t5
private theorem n5177_0_0j6 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5177_0_0v (fun _ => activeSpan128) n5177_0_0t6
private theorem n5177_0_0j7 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t7
private theorem n5177_0_0j8 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t8
private theorem n5177_0_0j9 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5177_0_0v (by simp) n5177_0_0t9
private theorem n5177_0_0j4 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5177_valid endpointValue5178_valid endpointPass5177_4
private theorem n5177_0_0j10 : SpanFeatureComponent (atomOwner ⟨5177,by decide⟩) 128 (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5177_valid endpointValue5178_valid endpointPass5177_10
theorem atomReplay5177 : Numerics.SpanFeatureBounds (atomOwner ⟨5177,by decide⟩) (atomSpan ⟨5177,by decide⟩) (atomLeft ⟨5177,by decide⟩) (atomRight ⟨5177,by decide⟩) := by
  have hs : atomSpan ⟨5177,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5177,by decide⟩ = (⟨3637260631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5177,by decide⟩ = (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5177_0_0j0
  · exact n5177_0_0j1
  · exact n5177_0_0j2
  · exact n5177_0_0j3
  · exact n5177_0_0j4
  · exact n5177_0_0j5
  · exact n5177_0_0j6
  · exact n5177_0_0j7
  · exact n5177_0_0j8
  · exact n5177_0_0j9
  · exact n5177_0_0j10
private theorem n5178_0_0j0 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t0
private theorem n5178_0_0j1 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t1
private theorem n5178_0_0j2 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t2
private theorem n5178_0_0j3 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t3
private theorem n5178_0_0j5 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t5
private theorem n5178_0_0j6 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5178_0_0v (fun _ => activeSpan128) n5178_0_0t6
private theorem n5178_0_0j7 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t7
private theorem n5178_0_0j8 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t8
private theorem n5178_0_0j9 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5178_0_0v (by simp) n5178_0_0t9
private theorem n5178_0_0j4 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5178_valid endpointValue5179_valid endpointPass5178_4
private theorem n5178_0_0j10 : SpanFeatureComponent (atomOwner ⟨5178,by decide⟩) 128 (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) (⟨16839681,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5178_valid endpointValue5179_valid endpointPass5178_10
theorem atomReplay5178 : Numerics.SpanFeatureBounds (atomOwner ⟨5178,by decide⟩) (atomSpan ⟨5178,by decide⟩) (atomLeft ⟨5178,by decide⟩) (atomRight ⟨5178,by decide⟩) := by
  have hs : atomSpan ⟨5178,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5178,by decide⟩ = (⟨29098526869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5178,by decide⟩ = (⟨16839681,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5178_0_0j0
  · exact n5178_0_0j1
  · exact n5178_0_0j2
  · exact n5178_0_0j3
  · exact n5178_0_0j4
  · exact n5178_0_0j5
  · exact n5178_0_0j6
  · exact n5178_0_0j7
  · exact n5178_0_0j8
  · exact n5178_0_0j9
  · exact n5178_0_0j10
private theorem n5179_0_0j0 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t0
private theorem n5179_0_0j1 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t1
private theorem n5179_0_0j2 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t2
private theorem n5179_0_0j3 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t3
private theorem n5179_0_0j5 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t5
private theorem n5179_0_0j6 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5179_0_0v (fun _ => activeSpan128) n5179_0_0t6
private theorem n5179_0_0j7 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t7
private theorem n5179_0_0j8 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t8
private theorem n5179_0_0j9 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5179_0_0v (by simp) n5179_0_0t9
private theorem n5179_0_0j4 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5179_valid endpointValue5180_valid endpointPass5179_4
private theorem n5179_0_0j10 : SpanFeatureComponent (atomOwner ⟨5179,by decide⟩) 128 (⟨16839681,26214400,by decide,by decide⟩ : ℚ) (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5179_valid endpointValue5180_valid endpointPass5179_10
theorem atomReplay5179 : Numerics.SpanFeatureBounds (atomOwner ⟨5179,by decide⟩) (atomSpan ⟨5179,by decide⟩) (atomLeft ⟨5179,by decide⟩) (atomRight ⟨5179,by decide⟩) := by
  have hs : atomSpan ⟨5179,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5179,by decide⟩ = (⟨16839681,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5179,by decide⟩ = (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5179_0_0j0
  · exact n5179_0_0j1
  · exact n5179_0_0j2
  · exact n5179_0_0j3
  · exact n5179_0_0j4
  · exact n5179_0_0j5
  · exact n5179_0_0j6
  · exact n5179_0_0j7
  · exact n5179_0_0j8
  · exact n5179_0_0j9
  · exact n5179_0_0j10
private theorem n5180_0_0j0 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t0
private theorem n5180_0_0j1 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t1
private theorem n5180_0_0j2 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t2
private theorem n5180_0_0j3 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t3
private theorem n5180_0_0j5 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t5
private theorem n5180_0_0j6 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5180_0_0v (fun _ => activeSpan128) n5180_0_0t6
private theorem n5180_0_0j7 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t7
private theorem n5180_0_0j8 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t8
private theorem n5180_0_0j9 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5180_0_0v (by simp) n5180_0_0t9
private theorem n5180_0_0j4 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5180_valid endpointValue5181_valid endpointPass5180_4
private theorem n5180_0_0j10 : SpanFeatureComponent (atomOwner ⟨5180,by decide⟩) 128 (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5180_valid endpointValue5181_valid endpointPass5180_10
theorem atomReplay5180 : Numerics.SpanFeatureBounds (atomOwner ⟨5180,by decide⟩) (atomSpan ⟨5180,by decide⟩) (atomLeft ⟨5180,by decide⟩) (atomRight ⟨5180,by decide⟩) := by
  have hs : atomSpan ⟨5180,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5180,by decide⟩ = (⟨29099410739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5180,by decide⟩ = (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5180_0_0j0
  · exact n5180_0_0j1
  · exact n5180_0_0j2
  · exact n5180_0_0j3
  · exact n5180_0_0j4
  · exact n5180_0_0j5
  · exact n5180_0_0j6
  · exact n5180_0_0j7
  · exact n5180_0_0j8
  · exact n5180_0_0j9
  · exact n5180_0_0j10
private theorem n5181_0_0j0 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t0
private theorem n5181_0_0j1 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t1
private theorem n5181_0_0j2 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t2
private theorem n5181_0_0j3 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t3
private theorem n5181_0_0j5 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t5
private theorem n5181_0_0j6 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5181_0_0v (fun _ => activeSpan128) n5181_0_0t6
private theorem n5181_0_0j7 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t7
private theorem n5181_0_0j8 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t8
private theorem n5181_0_0j9 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5181_0_0v (by simp) n5181_0_0t9
private theorem n5181_0_0j4 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5181_valid endpointValue5182_valid endpointPass5181_4
private theorem n5181_0_0j10 : SpanFeatureComponent (atomOwner ⟨5181,by decide⟩) 128 (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5181_valid endpointValue5182_valid endpointPass5181_10
theorem atomReplay5181 : Numerics.SpanFeatureBounds (atomOwner ⟨5181,by decide⟩) (atomSpan ⟨5181,by decide⟩) (atomLeft ⟨5181,by decide⟩) (atomRight ⟨5181,by decide⟩) := by
  have hs : atomSpan ⟨5181,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5181,by decide⟩ = (⟨3637481597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5181,by decide⟩ = (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5181_0_0j0
  · exact n5181_0_0j1
  · exact n5181_0_0j2
  · exact n5181_0_0j3
  · exact n5181_0_0j4
  · exact n5181_0_0j5
  · exact n5181_0_0j6
  · exact n5181_0_0j7
  · exact n5181_0_0j8
  · exact n5181_0_0j9
  · exact n5181_0_0j10
private theorem n5182_0_0j0 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t0
private theorem n5182_0_0j1 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t1
private theorem n5182_0_0j2 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t2
private theorem n5182_0_0j3 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t3
private theorem n5182_0_0j5 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t5
private theorem n5182_0_0j6 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5182_0_0v (fun _ => activeSpan128) n5182_0_0t6
private theorem n5182_0_0j7 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t7
private theorem n5182_0_0j8 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t8
private theorem n5182_0_0j9 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5182_0_0v (by simp) n5182_0_0t9
private theorem n5182_0_0j4 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5182_valid endpointValue5183_valid endpointPass5182_4
private theorem n5182_0_0j10 : SpanFeatureComponent (atomOwner ⟨5182,by decide⟩) 128 (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) (⟨56837377,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5182_valid endpointValue5183_valid endpointPass5182_10
theorem atomReplay5182 : Numerics.SpanFeatureBounds (atomOwner ⟨5182,by decide⟩) (atomSpan ⟨5182,by decide⟩) (atomLeft ⟨5182,by decide⟩) (atomRight ⟨5182,by decide⟩) := by
  have hs : atomSpan ⟨5182,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5182,by decide⟩ = (⟨1077788699,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5182,by decide⟩ = (⟨56837377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5182_0_0j0
  · exact n5182_0_0j1
  · exact n5182_0_0j2
  · exact n5182_0_0j3
  · exact n5182_0_0j4
  · exact n5182_0_0j5
  · exact n5182_0_0j6
  · exact n5182_0_0j7
  · exact n5182_0_0j8
  · exact n5182_0_0j9
  · exact n5182_0_0j10
private theorem n5183_0_0j0 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t0
private theorem n5183_0_0j1 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t1
private theorem n5183_0_0j2 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t2
private theorem n5183_0_0j3 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t3
private theorem n5183_0_0j5 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t5
private theorem n5183_0_0j6 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5183_0_0v (fun _ => activeSpan128) n5183_0_0t6
private theorem n5183_0_0j7 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t7
private theorem n5183_0_0j8 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t8
private theorem n5183_0_0j9 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5183_0_0v (by simp) n5183_0_0t9
private theorem n5183_0_0j4 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5183_valid endpointValue5184_valid endpointPass5183_4
private theorem n5183_0_0j10 : SpanFeatureComponent (atomOwner ⟨5183,by decide⟩) 128 (⟨56837377,88473600,by decide,by decide⟩ : ℚ) (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5183_valid endpointValue5184_valid endpointPass5183_10
theorem atomReplay5183 : Numerics.SpanFeatureBounds (atomOwner ⟨5183,by decide⟩) (atomSpan ⟨5183,by decide⟩) (atomLeft ⟨5183,by decide⟩) (atomRight ⟨5183,by decide⟩) := by
  have hs : atomSpan ⟨5183,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5183,by decide⟩ = (⟨56837377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5183,by decide⟩ = (⟨29101179223,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5183_0_0j0
  · exact n5183_0_0j1
  · exact n5183_0_0j2
  · exact n5183_0_0j3
  · exact n5183_0_0j4
  · exact n5183_0_0j5
  · exact n5183_0_0j6
  · exact n5183_0_0j7
  · exact n5183_0_0j8
  · exact n5183_0_0j9
  · exact n5183_0_0j10

theorem replayPart161 : CoversIndices AtomReplayed 5152 5184 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5152 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5152
  · intro h
    exact atomReplay5153
  · intro h
    exact atomReplay5154
  · intro h
    exact atomReplay5155
  · intro h
    exact atomReplay5156
  · intro h
    exact atomReplay5157
  · intro h
    exact atomReplay5158
  · intro h
    exact atomReplay5159
  · intro h
    exact atomReplay5160
  · intro h
    exact atomReplay5161
  · intro h
    exact atomReplay5162
  · intro h
    exact atomReplay5163
  · intro h
    exact atomReplay5164
  · intro h
    exact atomReplay5165
  · intro h
    exact atomReplay5166
  · intro h
    exact atomReplay5167
  · intro h
    exact atomReplay5168
  · intro h
    exact atomReplay5169
  · intro h
    exact atomReplay5170
  · intro h
    exact atomReplay5171
  · intro h
    exact atomReplay5172
  · intro h
    exact atomReplay5173
  · intro h
    exact atomReplay5174
  · intro h
    exact atomReplay5175
  · intro h
    exact atomReplay5176
  · intro h
    exact atomReplay5177
  · intro h
    exact atomReplay5178
  · intro h
    exact atomReplay5179
  · intro h
    exact atomReplay5180
  · intro h
    exact atomReplay5181
  · intro h
    exact atomReplay5182
  · intro h
    exact atomReplay5183
end Frankl.CertificateFeature
