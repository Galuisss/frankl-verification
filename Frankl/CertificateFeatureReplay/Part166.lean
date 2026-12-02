import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part166
import Frankl.CertificateFeatureReplay.Part164
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5312_0_0j0 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t0
private theorem n5312_0_0j1 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t1
private theorem n5312_0_0j2 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t2
private theorem n5312_0_0j3 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t3
private theorem n5312_0_0j5 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t5
private theorem n5312_0_0j6 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5312_0_0v (fun _ => activeSpan128) n5312_0_0t6
private theorem n5312_0_0j7 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t7
private theorem n5312_0_0j8 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t8
private theorem n5312_0_0j9 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5312_0_0v (by simp) n5312_0_0t9
private theorem n5312_0_0j4 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5312_valid endpointValue5313_valid endpointPass5312_4
private theorem n5312_0_0j10 : SpanFeatureComponent (atomOwner ⟨5312,by decide⟩) 128 (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5312_valid endpointValue5313_valid endpointPass5312_10
theorem atomReplay5312 : Numerics.SpanFeatureBounds (atomOwner ⟨5312,by decide⟩) (atomSpan ⟨5312,by decide⟩) (atomLeft ⟨5312,by decide⟩) (atomRight ⟨5312,by decide⟩) := by
  have hs : atomSpan ⟨5312,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5312,by decide⟩ = (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5312,by decide⟩ = (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5312_0_0j0
  · exact n5312_0_0j1
  · exact n5312_0_0j2
  · exact n5312_0_0j3
  · exact n5312_0_0j4
  · exact n5312_0_0j5
  · exact n5312_0_0j6
  · exact n5312_0_0j7
  · exact n5312_0_0j8
  · exact n5312_0_0j9
  · exact n5312_0_0j10
private theorem n5313_0_0j0 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t0
private theorem n5313_0_0j1 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t1
private theorem n5313_0_0j2 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t2
private theorem n5313_0_0j3 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t3
private theorem n5313_0_0j5 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t5
private theorem n5313_0_0j6 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5313_0_0v (fun _ => activeSpan128) n5313_0_0t6
private theorem n5313_0_0j7 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t7
private theorem n5313_0_0j8 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t8
private theorem n5313_0_0j9 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5313_0_0v (by simp) n5313_0_0t9
private theorem n5313_0_0j4 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5313_valid endpointValue5314_valid endpointPass5313_4
private theorem n5313_0_0j10 : SpanFeatureComponent (atomOwner ⟨5313,by decide⟩) 128 (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5313_valid endpointValue5314_valid endpointPass5313_10
theorem atomReplay5313 : Numerics.SpanFeatureBounds (atomOwner ⟨5313,by decide⟩) (atomSpan ⟨5313,by decide⟩) (atomLeft ⟨5313,by decide⟩) (atomRight ⟨5313,by decide⟩) := by
  have hs : atomSpan ⟨5313,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5313,by decide⟩ = (⟨3644553563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5313,by decide⟩ = (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5313_0_0j0
  · exact n5313_0_0j1
  · exact n5313_0_0j2
  · exact n5313_0_0j3
  · exact n5313_0_0j4
  · exact n5313_0_0j5
  · exact n5313_0_0j6
  · exact n5313_0_0j7
  · exact n5313_0_0j8
  · exact n5313_0_0j9
  · exact n5313_0_0j10
private theorem n5314_0_0j0 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t0
private theorem n5314_0_0j1 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t1
private theorem n5314_0_0j2 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t2
private theorem n5314_0_0j3 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t3
private theorem n5314_0_0j5 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t5
private theorem n5314_0_0j6 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5314_0_0v (fun _ => activeSpan128) n5314_0_0t6
private theorem n5314_0_0j7 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t7
private theorem n5314_0_0j8 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t8
private theorem n5314_0_0j9 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5314_0_0v (by simp) n5314_0_0t9
private theorem n5314_0_0j4 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5314_valid endpointValue5315_valid endpointPass5314_4
private theorem n5314_0_0j10 : SpanFeatureComponent (atomOwner ⟨5314,by decide⟩) 128 (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) (⟨455581601,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5314_valid endpointValue5315_valid endpointPass5314_10
theorem atomReplay5314 : Numerics.SpanFeatureBounds (atomOwner ⟨5314,by decide⟩) (atomSpan ⟨5314,by decide⟩) (atomLeft ⟨5314,by decide⟩) (atomRight ⟨5314,by decide⟩) := by
  have hs : atomSpan ⟨5314,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5314,by decide⟩ = (⟨1079882439,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5314,by decide⟩ = (⟨455581601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5314_0_0j0
  · exact n5314_0_0j1
  · exact n5314_0_0j2
  · exact n5314_0_0j3
  · exact n5314_0_0j4
  · exact n5314_0_0j5
  · exact n5314_0_0j6
  · exact n5314_0_0j7
  · exact n5314_0_0j8
  · exact n5314_0_0j9
  · exact n5314_0_0j10
private theorem n5315_0_0j0 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t0
private theorem n5315_0_0j1 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t1
private theorem n5315_0_0j2 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t2
private theorem n5315_0_0j3 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t3
private theorem n5315_0_0j5 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t5
private theorem n5315_0_0j6 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5315_0_0v (fun _ => activeSpan128) n5315_0_0t6
private theorem n5315_0_0j7 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t7
private theorem n5315_0_0j8 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t8
private theorem n5315_0_0j9 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5315_0_0v (by simp) n5315_0_0t9
private theorem n5315_0_0j4 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5315_valid endpointValue5316_valid endpointPass5315_4
private theorem n5315_0_0j10 : SpanFeatureComponent (atomOwner ⟨5315,by decide⟩) 128 (⟨455581601,707788800,by decide,by decide⟩ : ℚ) (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5315_valid endpointValue5316_valid endpointPass5315_10
theorem atomReplay5315 : Numerics.SpanFeatureBounds (atomOwner ⟨5315,by decide⟩) (atomSpan ⟨5315,by decide⟩) (atomLeft ⟨5315,by decide⟩) (atomRight ⟨5315,by decide⟩) := by
  have hs : atomSpan ⟨5315,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5315,by decide⟩ = (⟨455581601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5315,by decide⟩ = (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5315_0_0j0
  · exact n5315_0_0j1
  · exact n5315_0_0j2
  · exact n5315_0_0j3
  · exact n5315_0_0j4
  · exact n5315_0_0j5
  · exact n5315_0_0j6
  · exact n5315_0_0j7
  · exact n5315_0_0j8
  · exact n5315_0_0j9
  · exact n5315_0_0j10
private theorem n5316_0_0j0 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t0
private theorem n5316_0_0j1 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t1
private theorem n5316_0_0j2 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t2
private theorem n5316_0_0j3 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t3
private theorem n5316_0_0j5 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t5
private theorem n5316_0_0j6 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5316_0_0v (fun _ => activeSpan128) n5316_0_0t6
private theorem n5316_0_0j7 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t7
private theorem n5316_0_0j8 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t8
private theorem n5316_0_0j9 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5316_0_0v (by simp) n5316_0_0t9
private theorem n5316_0_0j4 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5316_valid endpointValue5317_valid endpointPass5316_4
private theorem n5316_0_0j10 : SpanFeatureComponent (atomOwner ⟨5316,by decide⟩) 128 (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) (⟨134990803,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5316_valid endpointValue5317_valid endpointPass5316_10
theorem atomReplay5316 : Numerics.SpanFeatureBounds (atomOwner ⟨5316,by decide⟩) (atomSpan ⟨5316,by decide⟩) (atomLeft ⟨5316,by decide⟩) (atomRight ⟨5316,by decide⟩) := by
  have hs : atomSpan ⟨5316,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5316,by decide⟩ = (⟨29157618331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5316,by decide⟩ = (⟨134990803,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5316_0_0j0
  · exact n5316_0_0j1
  · exact n5316_0_0j2
  · exact n5316_0_0j3
  · exact n5316_0_0j4
  · exact n5316_0_0j5
  · exact n5316_0_0j6
  · exact n5316_0_0j7
  · exact n5316_0_0j8
  · exact n5316_0_0j9
  · exact n5316_0_0j10
private theorem n5317_0_0j0 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t0
private theorem n5317_0_0j1 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t1
private theorem n5317_0_0j2 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t2
private theorem n5317_0_0j3 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t3
private theorem n5317_0_0j5 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t5
private theorem n5317_0_0j6 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5317_0_0v (fun _ => activeSpan128) n5317_0_0t6
private theorem n5317_0_0j7 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t7
private theorem n5317_0_0j8 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t8
private theorem n5317_0_0j9 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5317_0_0v (by simp) n5317_0_0t9
private theorem n5317_0_0j4 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5317_valid endpointValue5318_valid endpointPass5317_4
private theorem n5317_0_0j10 : SpanFeatureComponent (atomOwner ⟨5317,by decide⟩) 128 (⟨134990803,209715200,by decide,by decide⟩ : ℚ) (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5317_valid endpointValue5318_valid endpointPass5317_10
theorem atomReplay5317 : Numerics.SpanFeatureBounds (atomOwner ⟨5317,by decide⟩) (atomSpan ⟨5317,by decide⟩) (atomLeft ⟨5317,by decide⟩) (atomRight ⟨5317,by decide⟩) := by
  have hs : atomSpan ⟨5317,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5317,by decide⟩ = (⟨134990803,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5317,by decide⟩ = (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5317_0_0j0
  · exact n5317_0_0j1
  · exact n5317_0_0j2
  · exact n5317_0_0j3
  · exact n5317_0_0j4
  · exact n5317_0_0j5
  · exact n5317_0_0j6
  · exact n5317_0_0j7
  · exact n5317_0_0j8
  · exact n5317_0_0j9
  · exact n5317_0_0j10
private theorem n5318_0_0j0 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t0
private theorem n5318_0_0j1 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t1
private theorem n5318_0_0j2 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t2
private theorem n5318_0_0j3 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t3
private theorem n5318_0_0j5 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t5
private theorem n5318_0_0j6 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5318_0_0v (fun _ => activeSpan128) n5318_0_0t6
private theorem n5318_0_0j7 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t7
private theorem n5318_0_0j8 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t8
private theorem n5318_0_0j9 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5318_0_0v (by simp) n5318_0_0t9
private theorem n5318_0_0j4 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5318_valid endpointValue5319_valid endpointPass5318_4
private theorem n5318_0_0j10 : SpanFeatureComponent (atomOwner ⟨5318,by decide⟩) 128 (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) (⟨869,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5318_valid endpointValue5319_valid endpointPass5318_10
theorem atomReplay5318 : Numerics.SpanFeatureBounds (atomOwner ⟨5318,by decide⟩) (atomSpan ⟨5318,by decide⟩) (atomLeft ⟨5318,by decide⟩) (atomRight ⟨5318,by decide⟩) := by
  have hs : atomSpan ⟨5318,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5318,by decide⟩ = (⟨29158407809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5318,by decide⟩ = (⟨869,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5318_0_0j0
  · exact n5318_0_0j1
  · exact n5318_0_0j2
  · exact n5318_0_0j3
  · exact n5318_0_0j4
  · exact n5318_0_0j5
  · exact n5318_0_0j6
  · exact n5318_0_0j7
  · exact n5318_0_0j8
  · exact n5318_0_0j9
  · exact n5318_0_0j10
private theorem n5319_0_0j0 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t0
private theorem n5319_0_0j1 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t1
private theorem n5319_0_0j2 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t2
private theorem n5319_0_0j3 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t3
private theorem n5319_0_0j5 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t5
private theorem n5319_0_0j6 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5319_0_0v (fun _ => activeSpan128) n5319_0_0t6
private theorem n5319_0_0j7 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t7
private theorem n5319_0_0j8 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t8
private theorem n5319_0_0j9 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5319_0_0v (by simp) n5319_0_0t9
private theorem n5319_0_0j4 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5319_valid endpointValue5320_valid endpointPass5319_4
private theorem n5319_0_0j10 : SpanFeatureComponent (atomOwner ⟨5319,by decide⟩) 128 (⟨869,1350,by decide,by decide⟩ : ℚ) (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5319_valid endpointValue5320_valid endpointPass5319_10
theorem atomReplay5319 : Numerics.SpanFeatureBounds (atomOwner ⟨5319,by decide⟩) (atomSpan ⟨5319,by decide⟩) (atomLeft ⟨5319,by decide⟩) (atomRight ⟨5319,by decide⟩) := by
  have hs : atomSpan ⟨5319,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5319,by decide⟩ = (⟨869,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5319,by decide⟩ = (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5319_0_0j0
  · exact n5319_0_0j1
  · exact n5319_0_0j2
  · exact n5319_0_0j3
  · exact n5319_0_0j4
  · exact n5319_0_0j5
  · exact n5319_0_0j6
  · exact n5319_0_0j7
  · exact n5319_0_0j8
  · exact n5319_0_0j9
  · exact n5319_0_0j10
private theorem n5320_0_0j0 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t0
private theorem n5320_0_0j1 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t1
private theorem n5320_0_0j2 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t2
private theorem n5320_0_0j3 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t3
private theorem n5320_0_0j5 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t5
private theorem n5320_0_0j6 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5320_0_0v (fun _ => activeSpan128) n5320_0_0t6
private theorem n5320_0_0j7 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t7
private theorem n5320_0_0j8 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t8
private theorem n5320_0_0j9 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5320_0_0v (by simp) n5320_0_0t9
private theorem n5320_0_0j4 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5320_valid endpointValue5321_valid endpointPass5320_4
private theorem n5320_0_0j10 : SpanFeatureComponent (atomOwner ⟨5320,by decide⟩) 128 (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5320_valid endpointValue5321_valid endpointPass5320_10
theorem atomReplay5320 : Numerics.SpanFeatureBounds (atomOwner ⟨5320,by decide⟩) (atomSpan ⟨5320,by decide⟩) (atomLeft ⟨5320,by decide⟩) (atomRight ⟨5320,by decide⟩) := by
  have hs : atomSpan ⟨5320,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5320,by decide⟩ = (⟨1079970157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5320,by decide⟩ = (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5320_0_0j0
  · exact n5320_0_0j1
  · exact n5320_0_0j2
  · exact n5320_0_0j3
  · exact n5320_0_0j4
  · exact n5320_0_0j5
  · exact n5320_0_0j6
  · exact n5320_0_0j7
  · exact n5320_0_0j8
  · exact n5320_0_0j9
  · exact n5320_0_0j10
private theorem n5321_0_0j0 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t0
private theorem n5321_0_0j1 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t1
private theorem n5321_0_0j2 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t2
private theorem n5321_0_0j3 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t3
private theorem n5321_0_0j5 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t5
private theorem n5321_0_0j6 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5321_0_0v (fun _ => activeSpan128) n5321_0_0t6
private theorem n5321_0_0j7 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t7
private theorem n5321_0_0j8 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t8
private theorem n5321_0_0j9 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5321_0_0v (by simp) n5321_0_0t9
private theorem n5321_0_0j4 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5321_valid endpointValue5322_valid endpointPass5321_4
private theorem n5321_0_0j10 : SpanFeatureComponent (atomOwner ⟨5321,by decide⟩) 128 (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5321_valid endpointValue5322_valid endpointPass5321_10
theorem atomReplay5321 : Numerics.SpanFeatureBounds (atomOwner ⟨5321,by decide⟩) (atomSpan ⟨5321,by decide⟩) (atomLeft ⟨5321,by decide⟩) (atomRight ⟨5321,by decide⟩) := by
  have hs : atomSpan ⟨5321,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5321,by decide⟩ = (⟨3644948287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5321,by decide⟩ = (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5321_0_0j0
  · exact n5321_0_0j1
  · exact n5321_0_0j2
  · exact n5321_0_0j3
  · exact n5321_0_0j4
  · exact n5321_0_0j5
  · exact n5321_0_0j6
  · exact n5321_0_0j7
  · exact n5321_0_0j8
  · exact n5321_0_0j9
  · exact n5321_0_0j10
private theorem n5322_0_0j0 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t0
private theorem n5322_0_0j1 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t1
private theorem n5322_0_0j2 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t2
private theorem n5322_0_0j3 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t3
private theorem n5322_0_0j5 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t5
private theorem n5322_0_0j6 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5322_0_0v (fun _ => activeSpan128) n5322_0_0t6
private theorem n5322_0_0j7 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t7
private theorem n5322_0_0j8 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t8
private theorem n5322_0_0j9 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5322_0_0v (by simp) n5322_0_0t9
private theorem n5322_0_0j4 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5322_valid endpointValue5323_valid endpointPass5322_4
private theorem n5322_0_0j10 : SpanFeatureComponent (atomOwner ⟨5322,by decide⟩) 128 (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) (⟨16875213,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5322_valid endpointValue5323_valid endpointPass5322_10
theorem atomReplay5322 : Numerics.SpanFeatureBounds (atomOwner ⟨5322,by decide⟩) (atomSpan ⟨5322,by decide⟩) (atomLeft ⟨5322,by decide⟩) (atomRight ⟨5322,by decide⟩) := by
  have hs : atomSpan ⟨5322,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5322,by decide⟩ = (⟨29159977573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5322,by decide⟩ = (⟨16875213,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5322_0_0j0
  · exact n5322_0_0j1
  · exact n5322_0_0j2
  · exact n5322_0_0j3
  · exact n5322_0_0j4
  · exact n5322_0_0j5
  · exact n5322_0_0j6
  · exact n5322_0_0j7
  · exact n5322_0_0j8
  · exact n5322_0_0j9
  · exact n5322_0_0j10
private theorem n5323_0_0j0 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t0
private theorem n5323_0_0j1 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t1
private theorem n5323_0_0j2 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t2
private theorem n5323_0_0j3 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t3
private theorem n5323_0_0j5 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t5
private theorem n5323_0_0j6 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5323_0_0v (fun _ => activeSpan128) n5323_0_0t6
private theorem n5323_0_0j7 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t7
private theorem n5323_0_0j8 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t8
private theorem n5323_0_0j9 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5323_0_0v (by simp) n5323_0_0t9
private theorem n5323_0_0j4 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5323_valid endpointValue5324_valid endpointPass5323_4
private theorem n5323_0_0j10 : SpanFeatureComponent (atomOwner ⟨5323,by decide⟩) 128 (⟨16875213,26214400,by decide,by decide⟩ : ℚ) (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5323_valid endpointValue5324_valid endpointPass5323_10
theorem atomReplay5323 : Numerics.SpanFeatureBounds (atomOwner ⟨5323,by decide⟩) (atomSpan ⟨5323,by decide⟩) (atomLeft ⟨5323,by decide⟩) (atomRight ⟨5323,by decide⟩) := by
  have hs : atomSpan ⟨5323,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5323,by decide⟩ = (⟨16875213,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5323,by decide⟩ = (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5323_0_0j0
  · exact n5323_0_0j1
  · exact n5323_0_0j2
  · exact n5323_0_0j3
  · exact n5323_0_0j4
  · exact n5323_0_0j5
  · exact n5323_0_0j6
  · exact n5323_0_0j7
  · exact n5323_0_0j8
  · exact n5323_0_0j9
  · exact n5323_0_0j10
private theorem n5324_0_0j0 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t0
private theorem n5324_0_0j1 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t1
private theorem n5324_0_0j2 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t2
private theorem n5324_0_0j3 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t3
private theorem n5324_0_0j5 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t5
private theorem n5324_0_0j6 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5324_0_0v (fun _ => activeSpan128) n5324_0_0t6
private theorem n5324_0_0j7 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t7
private theorem n5324_0_0j8 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t8
private theorem n5324_0_0j9 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5324_0_0v (by simp) n5324_0_0t9
private theorem n5324_0_0j4 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5324_valid endpointValue5325_valid endpointPass5324_4
private theorem n5324_0_0j10 : SpanFeatureComponent (atomOwner ⟨5324,by decide⟩) 128 (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5324_valid endpointValue5325_valid endpointPass5324_10
theorem atomReplay5324 : Numerics.SpanFeatureBounds (atomOwner ⟨5324,by decide⟩) (atomSpan ⟨5324,by decide⟩) (atomLeft ⟨5324,by decide⟩) (atomRight ⟨5324,by decide⟩) := by
  have hs : atomSpan ⟨5324,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5324,by decide⟩ = (⟨29160757763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5324,by decide⟩ = (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5324_0_0j0
  · exact n5324_0_0j1
  · exact n5324_0_0j2
  · exact n5324_0_0j3
  · exact n5324_0_0j4
  · exact n5324_0_0j5
  · exact n5324_0_0j6
  · exact n5324_0_0j7
  · exact n5324_0_0j8
  · exact n5324_0_0j9
  · exact n5324_0_0j10
private theorem n5325_0_0j0 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t0
private theorem n5325_0_0j1 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t1
private theorem n5325_0_0j2 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t2
private theorem n5325_0_0j3 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t3
private theorem n5325_0_0j5 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t5
private theorem n5325_0_0j6 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5325_0_0v (fun _ => activeSpan128) n5325_0_0t6
private theorem n5325_0_0j7 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t7
private theorem n5325_0_0j8 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t8
private theorem n5325_0_0j9 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5325_0_0v (by simp) n5325_0_0t9
private theorem n5325_0_0j4 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5325_valid endpointValue5326_valid endpointPass5325_4
private theorem n5325_0_0j10 : SpanFeatureComponent (atomOwner ⟨5325,by decide⟩) 128 (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5325_valid endpointValue5326_valid endpointPass5325_10
theorem atomReplay5325 : Numerics.SpanFeatureBounds (atomOwner ⟨5325,by decide⟩) (atomSpan ⟨5325,by decide⟩) (atomLeft ⟨5325,by decide⟩) (atomRight ⟨5325,by decide⟩) := by
  have hs : atomSpan ⟨5325,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5325,by decide⟩ = (⟨3645143333,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5325,by decide⟩ = (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5325_0_0j0
  · exact n5325_0_0j1
  · exact n5325_0_0j2
  · exact n5325_0_0j3
  · exact n5325_0_0j4
  · exact n5325_0_0j5
  · exact n5325_0_0j6
  · exact n5325_0_0j7
  · exact n5325_0_0j8
  · exact n5325_0_0j9
  · exact n5325_0_0j10
private theorem n5326_0_0j0 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t0
private theorem n5326_0_0j1 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t1
private theorem n5326_0_0j2 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t2
private theorem n5326_0_0j3 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t3
private theorem n5326_0_0j5 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t5
private theorem n5326_0_0j6 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5326_0_0v (fun _ => activeSpan128) n5326_0_0t6
private theorem n5326_0_0j7 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t7
private theorem n5326_0_0j8 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t8
private theorem n5326_0_0j9 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5326_0_0v (by simp) n5326_0_0t9
private theorem n5326_0_0j4 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5326_valid endpointValue5327_valid endpointPass5326_4
private theorem n5326_0_0j10 : SpanFeatureComponent (atomOwner ⟨5326,by decide⟩) 128 (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) (⟨56956879,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5326_valid endpointValue5327_valid endpointPass5326_10
theorem atomReplay5326 : Numerics.SpanFeatureBounds (atomOwner ⟨5326,by decide⟩) (atomSpan ⟨5326,by decide⟩) (atomLeft ⟨5326,by decide⟩) (atomRight ⟨5326,by decide⟩) := by
  have hs : atomSpan ⟨5326,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5326,by decide⟩ = (⟨1080056843,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5326,by decide⟩ = (⟨56956879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5326_0_0j0
  · exact n5326_0_0j1
  · exact n5326_0_0j2
  · exact n5326_0_0j3
  · exact n5326_0_0j4
  · exact n5326_0_0j5
  · exact n5326_0_0j6
  · exact n5326_0_0j7
  · exact n5326_0_0j8
  · exact n5326_0_0j9
  · exact n5326_0_0j10
private theorem n5327_0_0j0 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t0
private theorem n5327_0_0j1 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t1
private theorem n5327_0_0j2 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t2
private theorem n5327_0_0j3 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t3
private theorem n5327_0_0j5 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t5
private theorem n5327_0_0j6 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5327_0_0v (fun _ => activeSpan128) n5327_0_0t6
private theorem n5327_0_0j7 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t7
private theorem n5327_0_0j8 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t8
private theorem n5327_0_0j9 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5327_0_0v (by simp) n5327_0_0t9
private theorem n5327_0_0j4 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5327_valid endpointValue5328_valid endpointPass5327_4
private theorem n5327_0_0j10 : SpanFeatureComponent (atomOwner ⟨5327,by decide⟩) 128 (⟨56956879,88473600,by decide,by decide⟩ : ℚ) (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5327_valid endpointValue5328_valid endpointPass5327_10
theorem atomReplay5327 : Numerics.SpanFeatureBounds (atomOwner ⟨5327,by decide⟩) (atomSpan ⟨5327,by decide⟩) (atomLeft ⟨5327,by decide⟩) (atomRight ⟨5327,by decide⟩) := by
  have hs : atomSpan ⟨5327,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5327,by decide⟩ = (⟨56956879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5327,by decide⟩ = (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5327_0_0j0
  · exact n5327_0_0j1
  · exact n5327_0_0j2
  · exact n5327_0_0j3
  · exact n5327_0_0j4
  · exact n5327_0_0j5
  · exact n5327_0_0j6
  · exact n5327_0_0j7
  · exact n5327_0_0j8
  · exact n5327_0_0j9
  · exact n5327_0_0j10
private theorem n5328_0_0j0 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t0
private theorem n5328_0_0j1 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t1
private theorem n5328_0_0j2 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t2
private theorem n5328_0_0j3 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t3
private theorem n5328_0_0j5 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t5
private theorem n5328_0_0j6 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5328_0_0v (fun _ => activeSpan128) n5328_0_0t6
private theorem n5328_0_0j7 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t7
private theorem n5328_0_0j8 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t8
private theorem n5328_0_0j9 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5328_0_0v (by simp) n5328_0_0t9
private theorem n5328_0_0j4 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5328_valid endpointValue5329_valid endpointPass5328_4
private theorem n5328_0_0j10 : SpanFeatureComponent (atomOwner ⟨5328,by decide⟩) 128 (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) (⟨135012473,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5328_valid endpointValue5329_valid endpointPass5328_10
theorem atomReplay5328 : Numerics.SpanFeatureBounds (atomOwner ⟨5328,by decide⟩) (atomSpan ⟨5328,by decide⟩) (atomLeft ⟨5328,by decide⟩) (atomRight ⟨5328,by decide⟩) := by
  have hs : atomSpan ⟨5328,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5328,by decide⟩ = (⟨29162308519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5328,by decide⟩ = (⟨135012473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5328_0_0j0
  · exact n5328_0_0j1
  · exact n5328_0_0j2
  · exact n5328_0_0j3
  · exact n5328_0_0j4
  · exact n5328_0_0j5
  · exact n5328_0_0j6
  · exact n5328_0_0j7
  · exact n5328_0_0j8
  · exact n5328_0_0j9
  · exact n5328_0_0j10
private theorem n5329_0_0j0 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t0
private theorem n5329_0_0j1 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t1
private theorem n5329_0_0j2 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t2
private theorem n5329_0_0j3 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t3
private theorem n5329_0_0j5 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t5
private theorem n5329_0_0j6 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5329_0_0v (fun _ => activeSpan128) n5329_0_0t6
private theorem n5329_0_0j7 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t7
private theorem n5329_0_0j8 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t8
private theorem n5329_0_0j9 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5329_0_0v (by simp) n5329_0_0t9
private theorem n5329_0_0j4 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5329_valid endpointValue5330_valid endpointPass5329_4
private theorem n5329_0_0j10 : SpanFeatureComponent (atomOwner ⟨5329,by decide⟩) 128 (⟨135012473,209715200,by decide,by decide⟩ : ℚ) (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5329_valid endpointValue5330_valid endpointPass5329_10
theorem atomReplay5329 : Numerics.SpanFeatureBounds (atomOwner ⟨5329,by decide⟩) (atomSpan ⟨5329,by decide⟩) (atomLeft ⟨5329,by decide⟩) (atomRight ⟨5329,by decide⟩) := by
  have hs : atomSpan ⟨5329,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5329,by decide⟩ = (⟨135012473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5329,by decide⟩ = (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5329_0_0j0
  · exact n5329_0_0j1
  · exact n5329_0_0j2
  · exact n5329_0_0j3
  · exact n5329_0_0j4
  · exact n5329_0_0j5
  · exact n5329_0_0j6
  · exact n5329_0_0j7
  · exact n5329_0_0j8
  · exact n5329_0_0j9
  · exact n5329_0_0j10
private theorem n5330_0_0j0 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t0
private theorem n5330_0_0j1 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t1
private theorem n5330_0_0j2 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t2
private theorem n5330_0_0j3 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t3
private theorem n5330_0_0j5 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t5
private theorem n5330_0_0j6 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5330_0_0v (fun _ => activeSpan128) n5330_0_0t6
private theorem n5330_0_0j7 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t7
private theorem n5330_0_0j8 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t8
private theorem n5330_0_0j9 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5330_0_0v (by simp) n5330_0_0t9
private theorem n5330_0_0j4 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5330_valid endpointValue5331_valid endpointPass5330_4
private theorem n5330_0_0j10 : SpanFeatureComponent (atomOwner ⟨5330,by decide⟩) 128 (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) (⟨455679109,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5330_valid endpointValue5331_valid endpointPass5330_10
theorem atomReplay5330 : Numerics.SpanFeatureBounds (atomOwner ⟨5330,by decide⟩) (atomSpan ⟨5330,by decide⟩) (atomLeft ⟨5330,by decide⟩) (atomRight ⟨5330,by decide⟩) := by
  have hs : atomSpan ⟨5330,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5330,by decide⟩ = (⟨29163078989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5330,by decide⟩ = (⟨455679109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5330_0_0j0
  · exact n5330_0_0j1
  · exact n5330_0_0j2
  · exact n5330_0_0j3
  · exact n5330_0_0j4
  · exact n5330_0_0j5
  · exact n5330_0_0j6
  · exact n5330_0_0j7
  · exact n5330_0_0j8
  · exact n5330_0_0j9
  · exact n5330_0_0j10
private theorem n5331_0_0j0 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t0
private theorem n5331_0_0j1 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t1
private theorem n5331_0_0j2 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t2
private theorem n5331_0_0j3 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t3
private theorem n5331_0_0j5 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t5
private theorem n5331_0_0j6 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5331_0_0v (fun _ => activeSpan128) n5331_0_0t6
private theorem n5331_0_0j7 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t7
private theorem n5331_0_0j8 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t8
private theorem n5331_0_0j9 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5331_0_0v (by simp) n5331_0_0t9
private theorem n5331_0_0j4 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5331_valid endpointValue5332_valid endpointPass5331_4
private theorem n5331_0_0j10 : SpanFeatureComponent (atomOwner ⟨5331,by decide⟩) 128 (⟨455679109,707788800,by decide,by decide⟩ : ℚ) (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5331_valid endpointValue5332_valid endpointPass5331_10
theorem atomReplay5331 : Numerics.SpanFeatureBounds (atomOwner ⟨5331,by decide⟩) (atomSpan ⟨5331,by decide⟩) (atomLeft ⟨5331,by decide⟩) (atomRight ⟨5331,by decide⟩) := by
  have hs : atomSpan ⟨5331,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5331,by decide⟩ = (⟨455679109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5331,by decide⟩ = (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5331_0_0j0
  · exact n5331_0_0j1
  · exact n5331_0_0j2
  · exact n5331_0_0j3
  · exact n5331_0_0j4
  · exact n5331_0_0j5
  · exact n5331_0_0j6
  · exact n5331_0_0j7
  · exact n5331_0_0j8
  · exact n5331_0_0j9
  · exact n5331_0_0j10
private theorem n5332_0_0j0 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t0
private theorem n5332_0_0j1 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t1
private theorem n5332_0_0j2 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t2
private theorem n5332_0_0j3 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t3
private theorem n5332_0_0j5 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t5
private theorem n5332_0_0j6 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5332_0_0v (fun _ => activeSpan128) n5332_0_0t6
private theorem n5332_0_0j7 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t7
private theorem n5332_0_0j8 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t8
private theorem n5332_0_0j9 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5332_0_0v (by simp) n5332_0_0t9
private theorem n5332_0_0j4 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5332_valid endpointValue5333_valid endpointPass5332_4
private theorem n5332_0_0j10 : SpanFeatureComponent (atomOwner ⟨5332,by decide⟩) 128 (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5332_valid endpointValue5333_valid endpointPass5332_10
theorem atomReplay5332 : Numerics.SpanFeatureBounds (atomOwner ⟨5332,by decide⟩) (atomSpan ⟨5332,by decide⟩) (atomLeft ⟨5332,by decide⟩) (atomRight ⟨5332,by decide⟩) := by
  have hs : atomSpan ⟨5332,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5332,by decide⟩ = (⟨1080142449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5332,by decide⟩ = (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5332_0_0j0
  · exact n5332_0_0j1
  · exact n5332_0_0j2
  · exact n5332_0_0j3
  · exact n5332_0_0j4
  · exact n5332_0_0j5
  · exact n5332_0_0j6
  · exact n5332_0_0j7
  · exact n5332_0_0j8
  · exact n5332_0_0j9
  · exact n5332_0_0j10
private theorem n5333_0_0j0 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t0
private theorem n5333_0_0j1 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t1
private theorem n5333_0_0j2 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t2
private theorem n5333_0_0j3 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t3
private theorem n5333_0_0j5 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t5
private theorem n5333_0_0j6 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5333_0_0v (fun _ => activeSpan128) n5333_0_0t6
private theorem n5333_0_0j7 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t7
private theorem n5333_0_0j8 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t8
private theorem n5333_0_0j9 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5333_0_0v (by simp) n5333_0_0t9
private theorem n5333_0_0j4 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5333_valid endpointValue5334_valid endpointPass5333_4
private theorem n5333_0_0j10 : SpanFeatureComponent (atomOwner ⟨5333,by decide⟩) 128 (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5333_valid endpointValue5334_valid endpointPass5333_10
theorem atomReplay5333 : Numerics.SpanFeatureBounds (atomOwner ⟨5333,by decide⟩) (atomSpan ⟨5333,by decide⟩) (atomLeft ⟨5333,by decide⟩) (atomRight ⟨5333,by decide⟩) := by
  have hs : atomSpan ⟨5333,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5333,by decide⟩ = (⟨3645528553,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5333,by decide⟩ = (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5333_0_0j0
  · exact n5333_0_0j1
  · exact n5333_0_0j2
  · exact n5333_0_0j3
  · exact n5333_0_0j4
  · exact n5333_0_0j5
  · exact n5333_0_0j6
  · exact n5333_0_0j7
  · exact n5333_0_0j8
  · exact n5333_0_0j9
  · exact n5333_0_0j10
private theorem n5334_0_0j0 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t0
private theorem n5334_0_0j1 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t1
private theorem n5334_0_0j2 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t2
private theorem n5334_0_0j3 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t3
private theorem n5334_0_0j5 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t5
private theorem n5334_0_0j6 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5334_0_0v (fun _ => activeSpan128) n5334_0_0t6
private theorem n5334_0_0j7 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t7
private theorem n5334_0_0j8 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t8
private theorem n5334_0_0j9 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5334_0_0v (by simp) n5334_0_0t9
private theorem n5334_0_0j4 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5334_valid endpointValue5335_valid endpointPass5334_4
private theorem n5334_0_0j10 : SpanFeatureComponent (atomOwner ⟨5334,by decide⟩) 128 (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) (⟨263717,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5334_valid endpointValue5335_valid endpointPass5334_10
theorem atomReplay5334 : Numerics.SpanFeatureBounds (atomOwner ⟨5334,by decide⟩) (atomSpan ⟨5334,by decide⟩) (atomLeft ⟨5334,by decide⟩) (atomRight ⟨5334,by decide⟩) := by
  have hs : atomSpan ⟨5334,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5334,by decide⟩ = (⟨29164609873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5334,by decide⟩ = (⟨263717,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5334_0_0j0
  · exact n5334_0_0j1
  · exact n5334_0_0j2
  · exact n5334_0_0j3
  · exact n5334_0_0j4
  · exact n5334_0_0j5
  · exact n5334_0_0j6
  · exact n5334_0_0j7
  · exact n5334_0_0j8
  · exact n5334_0_0j9
  · exact n5334_0_0j10
private theorem n5335_0_0j0 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t0
private theorem n5335_0_0j1 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t1
private theorem n5335_0_0j2 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t2
private theorem n5335_0_0j3 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t3
private theorem n5335_0_0j5 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t5
private theorem n5335_0_0j6 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5335_0_0v (fun _ => activeSpan128) n5335_0_0t6
private theorem n5335_0_0j7 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t7
private theorem n5335_0_0j8 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t8
private theorem n5335_0_0j9 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5335_0_0v (by simp) n5335_0_0t9
private theorem n5335_0_0j4 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5335_valid endpointValue5336_valid endpointPass5335_4
private theorem n5335_0_0j10 : SpanFeatureComponent (atomOwner ⟨5335,by decide⟩) 128 (⟨263717,409600,by decide,by decide⟩ : ℚ) (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5335_valid endpointValue5336_valid endpointPass5335_10
theorem atomReplay5335 : Numerics.SpanFeatureBounds (atomOwner ⟨5335,by decide⟩) (atomSpan ⟨5335,by decide⟩) (atomLeft ⟨5335,by decide⟩) (atomRight ⟨5335,by decide⟩) := by
  have hs : atomSpan ⟨5335,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5335,by decide⟩ = (⟨263717,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5335,by decide⟩ = (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5335_0_0j0
  · exact n5335_0_0j1
  · exact n5335_0_0j2
  · exact n5335_0_0j3
  · exact n5335_0_0j4
  · exact n5335_0_0j5
  · exact n5335_0_0j6
  · exact n5335_0_0j7
  · exact n5335_0_0j8
  · exact n5335_0_0j9
  · exact n5335_0_0j10
private theorem n5336_0_0j0 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t0
private theorem n5336_0_0j1 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t1
private theorem n5336_0_0j2 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t2
private theorem n5336_0_0j3 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t3
private theorem n5336_0_0j5 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t5
private theorem n5336_0_0j6 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5336_0_0v (fun _ => activeSpan128) n5336_0_0t6
private theorem n5336_0_0j7 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t7
private theorem n5336_0_0j8 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t8
private theorem n5336_0_0j9 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5336_0_0v (by simp) n5336_0_0t9
private theorem n5336_0_0j4 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5336_valid endpointValue5337_valid endpointPass5336_4
private theorem n5336_0_0j10 : SpanFeatureComponent (atomOwner ⟨5336,by decide⟩) 128 (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5336_valid endpointValue5337_valid endpointPass5336_10
theorem atomReplay5336 : Numerics.SpanFeatureBounds (atomOwner ⟨5336,by decide⟩) (atomSpan ⟨5336,by decide⟩) (atomLeft ⟨5336,by decide⟩) (atomRight ⟨5336,by decide⟩) := by
  have hs : atomSpan ⟨5336,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5336,by decide⟩ = (⟨29165370191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5336,by decide⟩ = (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5336_0_0j0
  · exact n5336_0_0j1
  · exact n5336_0_0j2
  · exact n5336_0_0j3
  · exact n5336_0_0j4
  · exact n5336_0_0j5
  · exact n5336_0_0j6
  · exact n5336_0_0j7
  · exact n5336_0_0j8
  · exact n5336_0_0j9
  · exact n5336_0_0j10
private theorem n5337_0_0j0 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t0
private theorem n5337_0_0j1 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t1
private theorem n5337_0_0j2 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t2
private theorem n5337_0_0j3 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t3
private theorem n5337_0_0j5 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t5
private theorem n5337_0_0j6 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5337_0_0v (fun _ => activeSpan128) n5337_0_0t6
private theorem n5337_0_0j7 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t7
private theorem n5337_0_0j8 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t8
private theorem n5337_0_0j9 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5337_0_0v (by simp) n5337_0_0t9
private theorem n5337_0_0j4 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5337_valid endpointValue5338_valid endpointPass5337_4
private theorem n5337_0_0j10 : SpanFeatureComponent (atomOwner ⟨5337,by decide⟩) 128 (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5337_valid endpointValue5338_valid endpointPass5337_10
theorem atomReplay5337 : Numerics.SpanFeatureBounds (atomOwner ⟨5337,by decide⟩) (atomSpan ⟨5337,by decide⟩) (atomLeft ⟨5337,by decide⟩) (atomRight ⟨5337,by decide⟩) := by
  have hs : atomSpan ⟨5337,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5337,by decide⟩ = (⟨3645718631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5337,by decide⟩ = (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5337_0_0j0
  · exact n5337_0_0j1
  · exact n5337_0_0j2
  · exact n5337_0_0j3
  · exact n5337_0_0j4
  · exact n5337_0_0j5
  · exact n5337_0_0j6
  · exact n5337_0_0j7
  · exact n5337_0_0j8
  · exact n5337_0_0j9
  · exact n5337_0_0j10
private theorem n5338_0_0j0 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t0
private theorem n5338_0_0j1 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t1
private theorem n5338_0_0j2 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t2
private theorem n5338_0_0j3 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t3
private theorem n5338_0_0j5 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t5
private theorem n5338_0_0j6 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5338_0_0v (fun _ => activeSpan128) n5338_0_0t6
private theorem n5338_0_0j7 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t7
private theorem n5338_0_0j8 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t8
private theorem n5338_0_0j9 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5338_0_0v (by simp) n5338_0_0t9
private theorem n5338_0_0j4 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5338_valid endpointValue5339_valid endpointPass5338_4
private theorem n5338_0_0j10 : SpanFeatureComponent (atomOwner ⟨5338,by decide⟩) 128 (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) (⟨455726627,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5338_valid endpointValue5339_valid endpointPass5338_10
theorem atomReplay5338 : Numerics.SpanFeatureBounds (atomOwner ⟨5338,by decide⟩) (atomSpan ⟨5338,by decide⟩) (atomLeft ⟨5338,by decide⟩) (atomRight ⟨5338,by decide⟩) := by
  have hs : atomSpan ⟨5338,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5338,by decide⟩ = (⟨1080226927,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5338,by decide⟩ = (⟨455726627,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5338_0_0j0
  · exact n5338_0_0j1
  · exact n5338_0_0j2
  · exact n5338_0_0j3
  · exact n5338_0_0j4
  · exact n5338_0_0j5
  · exact n5338_0_0j6
  · exact n5338_0_0j7
  · exact n5338_0_0j8
  · exact n5338_0_0j9
  · exact n5338_0_0j10
private theorem n5339_0_0j0 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t0
private theorem n5339_0_0j1 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t1
private theorem n5339_0_0j2 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t2
private theorem n5339_0_0j3 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t3
private theorem n5339_0_0j5 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t5
private theorem n5339_0_0j6 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5339_0_0v (fun _ => activeSpan128) n5339_0_0t6
private theorem n5339_0_0j7 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t7
private theorem n5339_0_0j8 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t8
private theorem n5339_0_0j9 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5339_0_0v (by simp) n5339_0_0t9
private theorem n5339_0_0j4 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5339_valid endpointValue5340_valid endpointPass5339_4
private theorem n5339_0_0j10 : SpanFeatureComponent (atomOwner ⟨5339,by decide⟩) 128 (⟨455726627,707788800,by decide,by decide⟩ : ℚ) (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5339_valid endpointValue5340_valid endpointPass5339_10
theorem atomReplay5339 : Numerics.SpanFeatureBounds (atomOwner ⟨5339,by decide⟩) (atomSpan ⟨5339,by decide⟩) (atomLeft ⟨5339,by decide⟩) (atomRight ⟨5339,by decide⟩) := by
  have hs : atomSpan ⟨5339,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5339,by decide⟩ = (⟨455726627,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5339,by decide⟩ = (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5339_0_0j0
  · exact n5339_0_0j1
  · exact n5339_0_0j2
  · exact n5339_0_0j3
  · exact n5339_0_0j4
  · exact n5339_0_0j5
  · exact n5339_0_0j6
  · exact n5339_0_0j7
  · exact n5339_0_0j8
  · exact n5339_0_0j9
  · exact n5339_0_0j10
private theorem n5340_0_0j0 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t0
private theorem n5340_0_0j1 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t1
private theorem n5340_0_0j2 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t2
private theorem n5340_0_0j3 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t3
private theorem n5340_0_0j5 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t5
private theorem n5340_0_0j6 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5340_0_0v (fun _ => activeSpan128) n5340_0_0t6
private theorem n5340_0_0j7 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t7
private theorem n5340_0_0j8 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t8
private theorem n5340_0_0j9 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5340_0_0v (by simp) n5340_0_0t9
private theorem n5340_0_0j4 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5340_valid endpointValue5341_valid endpointPass5340_4
private theorem n5340_0_0j10 : SpanFeatureComponent (atomOwner ⟨5340,by decide⟩) 128 (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) (⟨135033591,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5340_valid endpointValue5341_valid endpointPass5340_10
theorem atomReplay5340 : Numerics.SpanFeatureBounds (atomOwner ⟨5340,by decide⟩) (atomSpan ⟨5340,by decide⟩) (atomLeft ⟨5340,by decide⟩) (atomRight ⟨5340,by decide⟩) := by
  have hs : atomSpan ⟨5340,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5340,by decide⟩ = (⟨29166880339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5340,by decide⟩ = (⟨135033591,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5340_0_0j0
  · exact n5340_0_0j1
  · exact n5340_0_0j2
  · exact n5340_0_0j3
  · exact n5340_0_0j4
  · exact n5340_0_0j5
  · exact n5340_0_0j6
  · exact n5340_0_0j7
  · exact n5340_0_0j8
  · exact n5340_0_0j9
  · exact n5340_0_0j10
private theorem n5341_0_0j0 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t0
private theorem n5341_0_0j1 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t1
private theorem n5341_0_0j2 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t2
private theorem n5341_0_0j3 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t3
private theorem n5341_0_0j5 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t5
private theorem n5341_0_0j6 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5341_0_0v (fun _ => activeSpan128) n5341_0_0t6
private theorem n5341_0_0j7 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t7
private theorem n5341_0_0j8 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t8
private theorem n5341_0_0j9 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5341_0_0v (by simp) n5341_0_0t9
private theorem n5341_0_0j4 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5341_valid endpointValue5342_valid endpointPass5341_4
private theorem n5341_0_0j10 : SpanFeatureComponent (atomOwner ⟨5341,by decide⟩) 128 (⟨135033591,209715200,by decide,by decide⟩ : ℚ) (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5341_valid endpointValue5342_valid endpointPass5341_10
theorem atomReplay5341 : Numerics.SpanFeatureBounds (atomOwner ⟨5341,by decide⟩) (atomSpan ⟨5341,by decide⟩) (atomLeft ⟨5341,by decide⟩) (atomRight ⟨5341,by decide⟩) := by
  have hs : atomSpan ⟨5341,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5341,by decide⟩ = (⟨135033591,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5341,by decide⟩ = (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5341_0_0j0
  · exact n5341_0_0j1
  · exact n5341_0_0j2
  · exact n5341_0_0j3
  · exact n5341_0_0j4
  · exact n5341_0_0j5
  · exact n5341_0_0j6
  · exact n5341_0_0j7
  · exact n5341_0_0j8
  · exact n5341_0_0j9
  · exact n5341_0_0j10
private theorem n5342_0_0j0 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t0
private theorem n5342_0_0j1 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t1
private theorem n5342_0_0j2 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t2
private theorem n5342_0_0j3 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t3
private theorem n5342_0_0j5 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t5
private theorem n5342_0_0j6 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5342_0_0v (fun _ => activeSpan128) n5342_0_0t6
private theorem n5342_0_0j7 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t7
private theorem n5342_0_0j8 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t8
private theorem n5342_0_0j9 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5342_0_0v (by simp) n5342_0_0t9
private theorem n5342_0_0j4 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5342_valid endpointValue5343_valid endpointPass5342_4
private theorem n5342_0_0j10 : SpanFeatureComponent (atomOwner ⟨5342,by decide⟩) 128 (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) (⟨56968757,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5342_valid endpointValue5343_valid endpointPass5342_10
theorem atomReplay5342 : Numerics.SpanFeatureBounds (atomOwner ⟨5342,by decide⟩) (atomSpan ⟨5342,by decide⟩) (atomLeft ⟨5342,by decide⟩) (atomRight ⟨5342,by decide⟩) := by
  have hs : atomSpan ⟨5342,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5342,by decide⟩ = (⟨29167630073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5342,by decide⟩ = (⟨56968757,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5342_0_0j0
  · exact n5342_0_0j1
  · exact n5342_0_0j2
  · exact n5342_0_0j3
  · exact n5342_0_0j4
  · exact n5342_0_0j5
  · exact n5342_0_0j6
  · exact n5342_0_0j7
  · exact n5342_0_0j8
  · exact n5342_0_0j9
  · exact n5342_0_0j10
private theorem n5343_0_0j0 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t0
private theorem n5343_0_0j1 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t1
private theorem n5343_0_0j2 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t2
private theorem n5343_0_0j3 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t3
private theorem n5343_0_0j5 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t5
private theorem n5343_0_0j6 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5343_0_0v (fun _ => activeSpan128) n5343_0_0t6
private theorem n5343_0_0j7 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t7
private theorem n5343_0_0j8 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t8
private theorem n5343_0_0j9 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5343_0_0v (by simp) n5343_0_0t9
private theorem n5343_0_0j4 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5343_valid endpointValue5344_valid endpointPass5343_4
private theorem n5343_0_0j10 : SpanFeatureComponent (atomOwner ⟨5343,by decide⟩) 128 (⟨56968757,88473600,by decide,by decide⟩ : ℚ) (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5343_valid endpointValue5344_valid endpointPass5343_10
theorem atomReplay5343 : Numerics.SpanFeatureBounds (atomOwner ⟨5343,by decide⟩) (atomSpan ⟨5343,by decide⟩) (atomLeft ⟨5343,by decide⟩) (atomRight ⟨5343,by decide⟩) := by
  have hs : atomSpan ⟨5343,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5343,by decide⟩ = (⟨56968757,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5343,by decide⟩ = (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5343_0_0j0
  · exact n5343_0_0j1
  · exact n5343_0_0j2
  · exact n5343_0_0j3
  · exact n5343_0_0j4
  · exact n5343_0_0j5
  · exact n5343_0_0j6
  · exact n5343_0_0j7
  · exact n5343_0_0j8
  · exact n5343_0_0j9
  · exact n5343_0_0j10

theorem replayPart166 : CoversIndices AtomReplayed 5312 5344 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5312 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5312
  · intro h
    exact atomReplay5313
  · intro h
    exact atomReplay5314
  · intro h
    exact atomReplay5315
  · intro h
    exact atomReplay5316
  · intro h
    exact atomReplay5317
  · intro h
    exact atomReplay5318
  · intro h
    exact atomReplay5319
  · intro h
    exact atomReplay5320
  · intro h
    exact atomReplay5321
  · intro h
    exact atomReplay5322
  · intro h
    exact atomReplay5323
  · intro h
    exact atomReplay5324
  · intro h
    exact atomReplay5325
  · intro h
    exact atomReplay5326
  · intro h
    exact atomReplay5327
  · intro h
    exact atomReplay5328
  · intro h
    exact atomReplay5329
  · intro h
    exact atomReplay5330
  · intro h
    exact atomReplay5331
  · intro h
    exact atomReplay5332
  · intro h
    exact atomReplay5333
  · intro h
    exact atomReplay5334
  · intro h
    exact atomReplay5335
  · intro h
    exact atomReplay5336
  · intro h
    exact atomReplay5337
  · intro h
    exact atomReplay5338
  · intro h
    exact atomReplay5339
  · intro h
    exact atomReplay5340
  · intro h
    exact atomReplay5341
  · intro h
    exact atomReplay5342
  · intro h
    exact atomReplay5343
end Frankl.CertificateFeature
