import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part265
import Frankl.CertificateFeatureReplay.Part263
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8480_0_0j0 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t0
private theorem n8480_0_0j1 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t1
private theorem n8480_0_0j2 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t2
private theorem n8480_0_0j3 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t3
private theorem n8480_0_0j5 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t5
private theorem n8480_0_0j6 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8480_0_0v (fun _ => activeSpan133) n8480_0_0t6
private theorem n8480_0_0j7 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t7
private theorem n8480_0_0j8 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t8
private theorem n8480_0_0j9 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8480_0_0v (by simp) n8480_0_0t9
private theorem n8480_0_0j4 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8480_valid endpointValue8481_valid endpointPass8480_4
private theorem n8480_0_0j10 : SpanFeatureComponent (atomOwner ⟨8480,by decide⟩) 133 (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8480_valid endpointValue8481_valid endpointPass8480_10
theorem atomReplay8480 : Numerics.SpanFeatureBounds (atomOwner ⟨8480,by decide⟩) (atomSpan ⟨8480,by decide⟩) (atomLeft ⟨8480,by decide⟩) (atomRight ⟨8480,by decide⟩) := by
  have hs : atomSpan ⟨8480,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8480,by decide⟩ = (⟨30326030819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8480,by decide⟩ = (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8480_0_0j0
  · exact n8480_0_0j1
  · exact n8480_0_0j2
  · exact n8480_0_0j3
  · exact n8480_0_0j4
  · exact n8480_0_0j5
  · exact n8480_0_0j6
  · exact n8480_0_0j7
  · exact n8480_0_0j8
  · exact n8480_0_0j9
  · exact n8480_0_0j10
private theorem n8481_0_0j0 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t0
private theorem n8481_0_0j1 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t1
private theorem n8481_0_0j2 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t2
private theorem n8481_0_0j3 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t3
private theorem n8481_0_0j5 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t5
private theorem n8481_0_0j6 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8481_0_0v (fun _ => activeSpan133) n8481_0_0t6
private theorem n8481_0_0j7 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t7
private theorem n8481_0_0j8 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t8
private theorem n8481_0_0j9 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8481_0_0v (by simp) n8481_0_0t9
private theorem n8481_0_0j4 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8481_valid endpointValue8482_valid endpointPass8481_4
private theorem n8481_0_0j10 : SpanFeatureComponent (atomOwner ⟨8481,by decide⟩) 133 (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8481_valid endpointValue8482_valid endpointPass8481_10
theorem atomReplay8481 : Numerics.SpanFeatureBounds (atomOwner ⟨8481,by decide⟩) (atomSpan ⟨8481,by decide⟩) (atomLeft ⟨8481,by decide⟩) (atomRight ⟨8481,by decide⟩) := by
  have hs : atomSpan ⟨8481,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8481,by decide⟩ = (⟨3790789397,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8481,by decide⟩ = (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8481_0_0j0
  · exact n8481_0_0j1
  · exact n8481_0_0j2
  · exact n8481_0_0j3
  · exact n8481_0_0j4
  · exact n8481_0_0j5
  · exact n8481_0_0j6
  · exact n8481_0_0j7
  · exact n8481_0_0j8
  · exact n8481_0_0j9
  · exact n8481_0_0j10
private theorem n8482_0_0j0 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t0
private theorem n8482_0_0j1 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t1
private theorem n8482_0_0j2 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t2
private theorem n8482_0_0j3 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t3
private theorem n8482_0_0j5 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t5
private theorem n8482_0_0j6 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8482_0_0v (fun _ => activeSpan133) n8482_0_0t6
private theorem n8482_0_0j7 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t7
private theorem n8482_0_0j8 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t8
private theorem n8482_0_0j9 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8482_0_0v (by simp) n8482_0_0t9
private theorem n8482_0_0j4 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8482_valid endpointValue8483_valid endpointPass8482_4
private theorem n8482_0_0j10 : SpanFeatureComponent (atomOwner ⟨8482,by decide⟩) 133 (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) (⟨59232187,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8482_valid endpointValue8483_valid endpointPass8482_10
theorem atomReplay8482 : Numerics.SpanFeatureBounds (atomOwner ⟨8482,by decide⟩) (atomSpan ⟨8482,by decide⟩) (atomLeft ⟨8482,by decide⟩) (atomRight ⟨8482,by decide⟩) := by
  have hs : atomSpan ⟨8482,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8482,by decide⟩ = (⟨1123207339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8482,by decide⟩ = (⟨59232187,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8482_0_0j0
  · exact n8482_0_0j1
  · exact n8482_0_0j2
  · exact n8482_0_0j3
  · exact n8482_0_0j4
  · exact n8482_0_0j5
  · exact n8482_0_0j6
  · exact n8482_0_0j7
  · exact n8482_0_0j8
  · exact n8482_0_0j9
  · exact n8482_0_0j10
private theorem n8483_0_0j0 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t0
private theorem n8483_0_0j1 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t1
private theorem n8483_0_0j2 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t2
private theorem n8483_0_0j3 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t3
private theorem n8483_0_0j5 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t5
private theorem n8483_0_0j6 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8483_0_0v (fun _ => activeSpan133) n8483_0_0t6
private theorem n8483_0_0j7 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t7
private theorem n8483_0_0j8 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t8
private theorem n8483_0_0j9 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8483_0_0v (by simp) n8483_0_0t9
private theorem n8483_0_0j4 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8483_valid endpointValue8484_valid endpointPass8483_4
private theorem n8483_0_0j10 : SpanFeatureComponent (atomOwner ⟨8483,by decide⟩) 133 (⟨59232187,88473600,by decide,by decide⟩ : ℚ) (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8483_valid endpointValue8484_valid endpointPass8483_10
theorem atomReplay8483 : Numerics.SpanFeatureBounds (atomOwner ⟨8483,by decide⟩) (atomSpan ⟨8483,by decide⟩) (atomLeft ⟨8483,by decide⟩) (atomRight ⟨8483,by decide⟩) := by
  have hs : atomSpan ⟨8483,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8483,by decide⟩ = (⟨59232187,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8483,by decide⟩ = (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8483_0_0j0
  · exact n8483_0_0j1
  · exact n8483_0_0j2
  · exact n8483_0_0j3
  · exact n8483_0_0j4
  · exact n8483_0_0j5
  · exact n8483_0_0j6
  · exact n8483_0_0j7
  · exact n8483_0_0j8
  · exact n8483_0_0j9
  · exact n8483_0_0j10
private theorem n8484_0_0j0 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t0
private theorem n8484_0_0j1 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t1
private theorem n8484_0_0j2 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t2
private theorem n8484_0_0j3 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t3
private theorem n8484_0_0j5 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t5
private theorem n8484_0_0j6 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8484_0_0v (fun _ => activeSpan133) n8484_0_0t6
private theorem n8484_0_0j7 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t7
private theorem n8484_0_0j8 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t8
private theorem n8484_0_0j9 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8484_0_0v (by simp) n8484_0_0t9
private theorem n8484_0_0j4 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8484_valid endpointValue8485_valid endpointPass8484_4
private theorem n8484_0_0j10 : SpanFeatureComponent (atomOwner ⟨8484,by decide⟩) 133 (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) (⟨140404809,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8484_valid endpointValue8485_valid endpointPass8484_10
theorem atomReplay8484 : Numerics.SpanFeatureBounds (atomOwner ⟨8484,by decide⟩) (atomSpan ⟨8484,by decide⟩) (atomLeft ⟨8484,by decide⟩) (atomRight ⟨8484,by decide⟩) := by
  have hs : atomSpan ⟨8484,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8484,by decide⟩ = (⟨30327159943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8484,by decide⟩ = (⟨140404809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8484_0_0j0
  · exact n8484_0_0j1
  · exact n8484_0_0j2
  · exact n8484_0_0j3
  · exact n8484_0_0j4
  · exact n8484_0_0j5
  · exact n8484_0_0j6
  · exact n8484_0_0j7
  · exact n8484_0_0j8
  · exact n8484_0_0j9
  · exact n8484_0_0j10
private theorem n8485_0_0j0 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t0
private theorem n8485_0_0j1 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t1
private theorem n8485_0_0j2 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t2
private theorem n8485_0_0j3 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t3
private theorem n8485_0_0j5 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t5
private theorem n8485_0_0j6 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8485_0_0v (fun _ => activeSpan133) n8485_0_0t6
private theorem n8485_0_0j7 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t7
private theorem n8485_0_0j8 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t8
private theorem n8485_0_0j9 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8485_0_0v (by simp) n8485_0_0t9
private theorem n8485_0_0j4 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8485_valid endpointValue8486_valid endpointPass8485_4
private theorem n8485_0_0j10 : SpanFeatureComponent (atomOwner ⟨8485,by decide⟩) 133 (⟨140404809,209715200,by decide,by decide⟩ : ℚ) (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8485_valid endpointValue8486_valid endpointPass8485_10
theorem atomReplay8485 : Numerics.SpanFeatureBounds (atomOwner ⟨8485,by decide⟩) (atomSpan ⟨8485,by decide⟩) (atomLeft ⟨8485,by decide⟩) (atomRight ⟨8485,by decide⟩) := by
  have hs : atomSpan ⟨8485,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8485,by decide⟩ = (⟨140404809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8485,by decide⟩ = (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8485_0_0j0
  · exact n8485_0_0j1
  · exact n8485_0_0j2
  · exact n8485_0_0j3
  · exact n8485_0_0j4
  · exact n8485_0_0j5
  · exact n8485_0_0j6
  · exact n8485_0_0j7
  · exact n8485_0_0j8
  · exact n8485_0_0j9
  · exact n8485_0_0j10
private theorem n8486_0_0j0 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t0
private theorem n8486_0_0j1 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t1
private theorem n8486_0_0j2 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t2
private theorem n8486_0_0j3 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t3
private theorem n8486_0_0j5 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t5
private theorem n8486_0_0j6 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8486_0_0v (fun _ => activeSpan133) n8486_0_0t6
private theorem n8486_0_0j7 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t7
private theorem n8486_0_0j8 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t8
private theorem n8486_0_0j9 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8486_0_0v (by simp) n8486_0_0t9
private theorem n8486_0_0j4 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8486_valid endpointValue8487_valid endpointPass8486_4
private theorem n8486_0_0j10 : SpanFeatureComponent (atomOwner ⟨8486,by decide⟩) 133 (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) (⟨473874877,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8486_valid endpointValue8487_valid endpointPass8486_10
theorem atomReplay8486 : Numerics.SpanFeatureBounds (atomOwner ⟨8486,by decide⟩) (atomSpan ⟨8486,by decide⟩) (atomLeft ⟨8486,by decide⟩) (atomRight ⟨8486,by decide⟩) := by
  have hs : atomSpan ⟨8486,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8486,by decide⟩ = (⟨30327716141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8486,by decide⟩ = (⟨473874877,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8486_0_0j0
  · exact n8486_0_0j1
  · exact n8486_0_0j2
  · exact n8486_0_0j3
  · exact n8486_0_0j4
  · exact n8486_0_0j5
  · exact n8486_0_0j6
  · exact n8486_0_0j7
  · exact n8486_0_0j8
  · exact n8486_0_0j9
  · exact n8486_0_0j10
private theorem n8487_0_0j0 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t0
private theorem n8487_0_0j1 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t1
private theorem n8487_0_0j2 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t2
private theorem n8487_0_0j3 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t3
private theorem n8487_0_0j5 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t5
private theorem n8487_0_0j6 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8487_0_0v (fun _ => activeSpan133) n8487_0_0t6
private theorem n8487_0_0j7 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t7
private theorem n8487_0_0j8 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t8
private theorem n8487_0_0j9 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8487_0_0v (by simp) n8487_0_0t9
private theorem n8487_0_0j4 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8487_valid endpointValue8488_valid endpointPass8487_4
private theorem n8487_0_0j10 : SpanFeatureComponent (atomOwner ⟨8487,by decide⟩) 133 (⟨473874877,707788800,by decide,by decide⟩ : ℚ) (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8487_valid endpointValue8488_valid endpointPass8487_10
theorem atomReplay8487 : Numerics.SpanFeatureBounds (atomOwner ⟨8487,by decide⟩) (atomSpan ⟨8487,by decide⟩) (atomLeft ⟨8487,by decide⟩) (atomRight ⟨8487,by decide⟩) := by
  have hs : atomSpan ⟨8487,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8487,by decide⟩ = (⟨473874877,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8487,by decide⟩ = (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8487_0_0j0
  · exact n8487_0_0j1
  · exact n8487_0_0j2
  · exact n8487_0_0j3
  · exact n8487_0_0j4
  · exact n8487_0_0j5
  · exact n8487_0_0j6
  · exact n8487_0_0j7
  · exact n8487_0_0j8
  · exact n8487_0_0j9
  · exact n8487_0_0j10
private theorem n8488_0_0j0 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t0
private theorem n8488_0_0j1 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t1
private theorem n8488_0_0j2 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t2
private theorem n8488_0_0j3 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t3
private theorem n8488_0_0j5 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t5
private theorem n8488_0_0j6 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8488_0_0v (fun _ => activeSpan133) n8488_0_0t6
private theorem n8488_0_0j7 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t7
private theorem n8488_0_0j8 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t8
private theorem n8488_0_0j9 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8488_0_0v (by simp) n8488_0_0t9
private theorem n8488_0_0j4 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8488_valid endpointValue8489_valid endpointPass8488_4
private theorem n8488_0_0j10 : SpanFeatureComponent (atomOwner ⟨8488,by decide⟩) 133 (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8488_valid endpointValue8489_valid endpointPass8488_10
theorem atomReplay8488 : Numerics.SpanFeatureBounds (atomOwner ⟨8488,by decide⟩) (atomSpan ⟨8488,by decide⟩) (atomLeft ⟨8488,by decide⟩) (atomRight ⟨8488,by decide⟩) := by
  have hs : atomSpan ⟨8488,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8488,by decide⟩ = (⟨1123269137,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8488,by decide⟩ = (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8488_0_0j0
  · exact n8488_0_0j1
  · exact n8488_0_0j2
  · exact n8488_0_0j3
  · exact n8488_0_0j4
  · exact n8488_0_0j5
  · exact n8488_0_0j6
  · exact n8488_0_0j7
  · exact n8488_0_0j8
  · exact n8488_0_0j9
  · exact n8488_0_0j10
private theorem n8489_0_0j0 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t0
private theorem n8489_0_0j1 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t1
private theorem n8489_0_0j2 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t2
private theorem n8489_0_0j3 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t3
private theorem n8489_0_0j5 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t5
private theorem n8489_0_0j6 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8489_0_0v (fun _ => activeSpan133) n8489_0_0t6
private theorem n8489_0_0j7 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t7
private theorem n8489_0_0j8 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t8
private theorem n8489_0_0j9 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8489_0_0v (by simp) n8489_0_0t9
private theorem n8489_0_0j4 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8489_valid endpointValue8490_valid endpointPass8489_4
private theorem n8489_0_0j10 : SpanFeatureComponent (atomOwner ⟨8489,by decide⟩) 133 (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8489_valid endpointValue8490_valid endpointPass8489_10
theorem atomReplay8489 : Numerics.SpanFeatureBounds (atomOwner ⟨8489,by decide⟩) (atomSpan ⟨8489,by decide⟩) (atomLeft ⟨8489,by decide⟩) (atomRight ⟨8489,by decide⟩) := by
  have hs : atomSpan ⟨8489,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8489,by decide⟩ = (⟨3791067481,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8489,by decide⟩ = (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8489_0_0j0
  · exact n8489_0_0j1
  · exact n8489_0_0j2
  · exact n8489_0_0j3
  · exact n8489_0_0j4
  · exact n8489_0_0j5
  · exact n8489_0_0j6
  · exact n8489_0_0j7
  · exact n8489_0_0j8
  · exact n8489_0_0j9
  · exact n8489_0_0j10
private theorem n8490_0_0j0 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t0
private theorem n8490_0_0j1 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t1
private theorem n8490_0_0j2 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t2
private theorem n8490_0_0j3 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t3
private theorem n8490_0_0j5 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t5
private theorem n8490_0_0j6 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8490_0_0v (fun _ => activeSpan133) n8490_0_0t6
private theorem n8490_0_0j7 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t7
private theorem n8490_0_0j8 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t8
private theorem n8490_0_0j9 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8490_0_0v (by simp) n8490_0_0t9
private theorem n8490_0_0j4 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8490_valid endpointValue8491_valid endpointPass8490_4
private theorem n8490_0_0j10 : SpanFeatureComponent (atomOwner ⟨8490,by decide⟩) 133 (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) (⟨274243,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8490_valid endpointValue8491_valid endpointPass8490_10
theorem atomReplay8490 : Numerics.SpanFeatureBounds (atomOwner ⟨8490,by decide⟩) (atomSpan ⟨8490,by decide⟩) (atomLeft ⟨8490,by decide⟩) (atomRight ⟨8490,by decide⟩) := by
  have hs : atomSpan ⟨8490,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8490,by decide⟩ = (⟨30328811569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8490,by decide⟩ = (⟨274243,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8490_0_0j0
  · exact n8490_0_0j1
  · exact n8490_0_0j2
  · exact n8490_0_0j3
  · exact n8490_0_0j4
  · exact n8490_0_0j5
  · exact n8490_0_0j6
  · exact n8490_0_0j7
  · exact n8490_0_0j8
  · exact n8490_0_0j9
  · exact n8490_0_0j10
private theorem n8491_0_0j0 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t0
private theorem n8491_0_0j1 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t1
private theorem n8491_0_0j2 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t2
private theorem n8491_0_0j3 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t3
private theorem n8491_0_0j5 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t5
private theorem n8491_0_0j6 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8491_0_0v (fun _ => activeSpan133) n8491_0_0t6
private theorem n8491_0_0j7 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t7
private theorem n8491_0_0j8 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t8
private theorem n8491_0_0j9 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8491_0_0v (by simp) n8491_0_0t9
private theorem n8491_0_0j4 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8491_valid endpointValue8492_valid endpointPass8491_4
private theorem n8491_0_0j10 : SpanFeatureComponent (atomOwner ⟨8491,by decide⟩) 133 (⟨274243,409600,by decide,by decide⟩ : ℚ) (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8491_valid endpointValue8492_valid endpointPass8491_10
theorem atomReplay8491 : Numerics.SpanFeatureBounds (atomOwner ⟨8491,by decide⟩) (atomSpan ⟨8491,by decide⟩) (atomLeft ⟨8491,by decide⟩) (atomRight ⟨8491,by decide⟩) := by
  have hs : atomSpan ⟨8491,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8491,by decide⟩ = (⟨274243,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8491,by decide⟩ = (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8491_0_0j0
  · exact n8491_0_0j1
  · exact n8491_0_0j2
  · exact n8491_0_0j3
  · exact n8491_0_0j4
  · exact n8491_0_0j5
  · exact n8491_0_0j6
  · exact n8491_0_0j7
  · exact n8491_0_0j8
  · exact n8491_0_0j9
  · exact n8491_0_0j10
private theorem n8492_0_0j0 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t0
private theorem n8492_0_0j1 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t1
private theorem n8492_0_0j2 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t2
private theorem n8492_0_0j3 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t3
private theorem n8492_0_0j5 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t5
private theorem n8492_0_0j6 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8492_0_0v (fun _ => activeSpan133) n8492_0_0t6
private theorem n8492_0_0j7 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t7
private theorem n8492_0_0j8 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t8
private theorem n8492_0_0j9 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8492_0_0v (by simp) n8492_0_0t9
private theorem n8492_0_0j4 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8492_valid endpointValue8493_valid endpointPass8492_4
private theorem n8492_0_0j10 : SpanFeatureComponent (atomOwner ⟨8492,by decide⟩) 133 (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8492_valid endpointValue8493_valid endpointPass8492_10
theorem atomReplay8492 : Numerics.SpanFeatureBounds (atomOwner ⟨8492,by decide⟩) (atomSpan ⟨8492,by decide⟩) (atomLeft ⟨8492,by decide⟩) (atomRight ⟨8492,by decide⟩) := by
  have hs : atomSpan ⟨8492,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8492,by decide⟩ = (⟨30329350703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8492,by decide⟩ = (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8492_0_0j0
  · exact n8492_0_0j1
  · exact n8492_0_0j2
  · exact n8492_0_0j3
  · exact n8492_0_0j4
  · exact n8492_0_0j5
  · exact n8492_0_0j6
  · exact n8492_0_0j7
  · exact n8492_0_0j8
  · exact n8492_0_0j9
  · exact n8492_0_0j10
private theorem n8493_0_0j0 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t0
private theorem n8493_0_0j1 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t1
private theorem n8493_0_0j2 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t2
private theorem n8493_0_0j3 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t3
private theorem n8493_0_0j5 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t5
private theorem n8493_0_0j6 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8493_0_0v (fun _ => activeSpan133) n8493_0_0t6
private theorem n8493_0_0j7 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t7
private theorem n8493_0_0j8 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t8
private theorem n8493_0_0j9 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8493_0_0v (by simp) n8493_0_0t9
private theorem n8493_0_0j4 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8493_valid endpointValue8494_valid endpointPass8493_4
private theorem n8493_0_0j10 : SpanFeatureComponent (atomOwner ⟨8493,by decide⟩) 133 (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8493_valid endpointValue8494_valid endpointPass8493_10
theorem atomReplay8493 : Numerics.SpanFeatureBounds (atomOwner ⟨8493,by decide⟩) (atomSpan ⟨8493,by decide⟩) (atomLeft ⟨8493,by decide⟩) (atomRight ⟨8493,by decide⟩) := by
  have hs : atomSpan ⟨8493,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8493,by decide⟩ = (⟨3791202263,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8493,by decide⟩ = (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8493_0_0j0
  · exact n8493_0_0j1
  · exact n8493_0_0j2
  · exact n8493_0_0j3
  · exact n8493_0_0j4
  · exact n8493_0_0j5
  · exact n8493_0_0j6
  · exact n8493_0_0j7
  · exact n8493_0_0j8
  · exact n8493_0_0j9
  · exact n8493_0_0j10
private theorem n8494_0_0j0 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t0
private theorem n8494_0_0j1 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t1
private theorem n8494_0_0j2 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t2
private theorem n8494_0_0j3 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t3
private theorem n8494_0_0j5 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t5
private theorem n8494_0_0j6 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8494_0_0v (fun _ => activeSpan133) n8494_0_0t6
private theorem n8494_0_0j7 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t7
private theorem n8494_0_0j8 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t8
private theorem n8494_0_0j9 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8494_0_0v (by simp) n8494_0_0t9
private theorem n8494_0_0j4 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8494_valid endpointValue8495_valid endpointPass8494_4
private theorem n8494_0_0j10 : SpanFeatureComponent (atomOwner ⟨8494,by decide⟩) 133 (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) (⟨473908571,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8494_valid endpointValue8495_valid endpointPass8494_10
theorem atomReplay8494 : Numerics.SpanFeatureBounds (atomOwner ⟨8494,by decide⟩) (atomSpan ⟨8494,by decide⟩) (atomLeft ⟨8494,by decide⟩) (atomRight ⟨8494,by decide⟩) := by
  have hs : atomSpan ⟨8494,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8494,by decide⟩ = (⟨1123329039,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8494,by decide⟩ = (⟨473908571,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8494_0_0j0
  · exact n8494_0_0j1
  · exact n8494_0_0j2
  · exact n8494_0_0j3
  · exact n8494_0_0j4
  · exact n8494_0_0j5
  · exact n8494_0_0j6
  · exact n8494_0_0j7
  · exact n8494_0_0j8
  · exact n8494_0_0j9
  · exact n8494_0_0j10
private theorem n8495_0_0j0 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t0
private theorem n8495_0_0j1 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t1
private theorem n8495_0_0j2 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t2
private theorem n8495_0_0j3 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t3
private theorem n8495_0_0j5 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t5
private theorem n8495_0_0j6 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8495_0_0v (fun _ => activeSpan133) n8495_0_0t6
private theorem n8495_0_0j7 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t7
private theorem n8495_0_0j8 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t8
private theorem n8495_0_0j9 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8495_0_0v (by simp) n8495_0_0t9
private theorem n8495_0_0j4 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8495_valid endpointValue8496_valid endpointPass8495_4
private theorem n8495_0_0j10 : SpanFeatureComponent (atomOwner ⟨8495,by decide⟩) 133 (⟨473908571,707788800,by decide,by decide⟩ : ℚ) (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8495_valid endpointValue8496_valid endpointPass8495_10
theorem atomReplay8495 : Numerics.SpanFeatureBounds (atomOwner ⟨8495,by decide⟩) (atomSpan ⟨8495,by decide⟩) (atomLeft ⟨8495,by decide⟩) (atomRight ⟨8495,by decide⟩) := by
  have hs : atomSpan ⟨8495,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8495,by decide⟩ = (⟨473908571,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8495,by decide⟩ = (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8495_0_0j0
  · exact n8495_0_0j1
  · exact n8495_0_0j2
  · exact n8495_0_0j3
  · exact n8495_0_0j4
  · exact n8495_0_0j5
  · exact n8495_0_0j6
  · exact n8495_0_0j7
  · exact n8495_0_0j8
  · exact n8495_0_0j9
  · exact n8495_0_0j10
private theorem n8496_0_0j0 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t0
private theorem n8496_0_0j1 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t1
private theorem n8496_0_0j2 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t2
private theorem n8496_0_0j3 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t3
private theorem n8496_0_0j5 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t5
private theorem n8496_0_0j6 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8496_0_0v (fun _ => activeSpan133) n8496_0_0t6
private theorem n8496_0_0j7 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t7
private theorem n8496_0_0j8 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t8
private theorem n8496_0_0j9 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8496_0_0v (by simp) n8496_0_0t9
private theorem n8496_0_0j4 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8496_valid endpointValue8497_valid endpointPass8496_4
private theorem n8496_0_0j10 : SpanFeatureComponent (atomOwner ⟨8496,by decide⟩) 133 (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) (⟨140419783,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8496_valid endpointValue8497_valid endpointPass8496_10
theorem atomReplay8496 : Numerics.SpanFeatureBounds (atomOwner ⟨8496,by decide⟩) (atomSpan ⟨8496,by decide⟩) (atomLeft ⟨8496,by decide⟩) (atomRight ⟨8496,by decide⟩) := by
  have hs : atomSpan ⟨8496,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8496,by decide⟩ = (⟨30330411571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8496,by decide⟩ = (⟨140419783,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8496_0_0j0
  · exact n8496_0_0j1
  · exact n8496_0_0j2
  · exact n8496_0_0j3
  · exact n8496_0_0j4
  · exact n8496_0_0j5
  · exact n8496_0_0j6
  · exact n8496_0_0j7
  · exact n8496_0_0j8
  · exact n8496_0_0j9
  · exact n8496_0_0j10
private theorem n8497_0_0j0 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t0
private theorem n8497_0_0j1 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t1
private theorem n8497_0_0j2 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t2
private theorem n8497_0_0j3 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t3
private theorem n8497_0_0j5 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t5
private theorem n8497_0_0j6 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8497_0_0v (fun _ => activeSpan133) n8497_0_0t6
private theorem n8497_0_0j7 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t7
private theorem n8497_0_0j8 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t8
private theorem n8497_0_0j9 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8497_0_0v (by simp) n8497_0_0t9
private theorem n8497_0_0j4 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8497_valid endpointValue8498_valid endpointPass8497_4
private theorem n8497_0_0j10 : SpanFeatureComponent (atomOwner ⟨8497,by decide⟩) 133 (⟨140419783,209715200,by decide,by decide⟩ : ℚ) (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8497_valid endpointValue8498_valid endpointPass8497_10
theorem atomReplay8497 : Numerics.SpanFeatureBounds (atomOwner ⟨8497,by decide⟩) (atomSpan ⟨8497,by decide⟩) (atomLeft ⟨8497,by decide⟩) (atomRight ⟨8497,by decide⟩) := by
  have hs : atomSpan ⟨8497,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8497,by decide⟩ = (⟨140419783,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8497,by decide⟩ = (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8497_0_0j0
  · exact n8497_0_0j1
  · exact n8497_0_0j2
  · exact n8497_0_0j3
  · exact n8497_0_0j4
  · exact n8497_0_0j5
  · exact n8497_0_0j6
  · exact n8497_0_0j7
  · exact n8497_0_0j8
  · exact n8497_0_0j9
  · exact n8497_0_0j10
private theorem n8498_0_0j0 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t0
private theorem n8498_0_0j1 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t1
private theorem n8498_0_0j2 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t2
private theorem n8498_0_0j3 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t3
private theorem n8498_0_0j5 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t5
private theorem n8498_0_0j6 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8498_0_0v (fun _ => activeSpan133) n8498_0_0t6
private theorem n8498_0_0j7 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t7
private theorem n8498_0_0j8 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t8
private theorem n8498_0_0j9 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8498_0_0v (by simp) n8498_0_0t9
private theorem n8498_0_0j4 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8498_valid endpointValue8499_valid endpointPass8498_4
private theorem n8498_0_0j10 : SpanFeatureComponent (atomOwner ⟨8498,by decide⟩) 133 (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) (⟨59240609,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8498_valid endpointValue8499_valid endpointPass8498_10
theorem atomReplay8498 : Numerics.SpanFeatureBounds (atomOwner ⟨8498,by decide⟩) (atomSpan ⟨8498,by decide⟩) (atomLeft ⟨8498,by decide⟩) (atomRight ⟨8498,by decide⟩) := by
  have hs : atomSpan ⟨8498,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8498,by decide⟩ = (⟨30330933209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8498,by decide⟩ = (⟨59240609,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8498_0_0j0
  · exact n8498_0_0j1
  · exact n8498_0_0j2
  · exact n8498_0_0j3
  · exact n8498_0_0j4
  · exact n8498_0_0j5
  · exact n8498_0_0j6
  · exact n8498_0_0j7
  · exact n8498_0_0j8
  · exact n8498_0_0j9
  · exact n8498_0_0j10
private theorem n8499_0_0j0 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t0
private theorem n8499_0_0j1 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t1
private theorem n8499_0_0j2 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t2
private theorem n8499_0_0j3 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t3
private theorem n8499_0_0j5 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t5
private theorem n8499_0_0j6 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8499_0_0v (fun _ => activeSpan133) n8499_0_0t6
private theorem n8499_0_0j7 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t7
private theorem n8499_0_0j8 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t8
private theorem n8499_0_0j9 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8499_0_0v (by simp) n8499_0_0t9
private theorem n8499_0_0j4 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8499_valid endpointValue8500_valid endpointPass8499_4
private theorem n8499_0_0j10 : SpanFeatureComponent (atomOwner ⟨8499,by decide⟩) 133 (⟨59240609,88473600,by decide,by decide⟩ : ℚ) (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8499_valid endpointValue8500_valid endpointPass8499_10
theorem atomReplay8499 : Numerics.SpanFeatureBounds (atomOwner ⟨8499,by decide⟩) (atomSpan ⟨8499,by decide⟩) (atomLeft ⟨8499,by decide⟩) (atomRight ⟨8499,by decide⟩) := by
  have hs : atomSpan ⟨8499,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8499,by decide⟩ = (⟨59240609,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8499,by decide⟩ = (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8499_0_0j0
  · exact n8499_0_0j1
  · exact n8499_0_0j2
  · exact n8499_0_0j3
  · exact n8499_0_0j4
  · exact n8499_0_0j5
  · exact n8499_0_0j6
  · exact n8499_0_0j7
  · exact n8499_0_0j8
  · exact n8499_0_0j9
  · exact n8499_0_0j10
private theorem n8500_0_0j0 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t0
private theorem n8500_0_0j1 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t1
private theorem n8500_0_0j2 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t2
private theorem n8500_0_0j3 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t3
private theorem n8500_0_0j5 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t5
private theorem n8500_0_0j6 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8500_0_0v (fun _ => activeSpan133) n8500_0_0t6
private theorem n8500_0_0j7 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t7
private theorem n8500_0_0j8 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t8
private theorem n8500_0_0j9 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8500_0_0v (by simp) n8500_0_0t9
private theorem n8500_0_0j4 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8500_valid endpointValue8501_valid endpointPass8500_4
private theorem n8500_0_0j10 : SpanFeatureComponent (atomOwner ⟨8500,by decide⟩) 133 (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8500_valid endpointValue8501_valid endpointPass8500_10
theorem atomReplay8500 : Numerics.SpanFeatureBounds (atomOwner ⟨8500,by decide⟩) (atomSpan ⟨8500,by decide⟩) (atomLeft ⟨8500,by decide⟩) (atomRight ⟨8500,by decide⟩) := by
  have hs : atomSpan ⟨8500,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8500,by decide⟩ = (⟨1123386997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8500,by decide⟩ = (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8500_0_0j0
  · exact n8500_0_0j1
  · exact n8500_0_0j2
  · exact n8500_0_0j3
  · exact n8500_0_0j4
  · exact n8500_0_0j5
  · exact n8500_0_0j6
  · exact n8500_0_0j7
  · exact n8500_0_0j8
  · exact n8500_0_0j9
  · exact n8500_0_0j10
private theorem n8501_0_0j0 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t0
private theorem n8501_0_0j1 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t1
private theorem n8501_0_0j2 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t2
private theorem n8501_0_0j3 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t3
private theorem n8501_0_0j5 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t5
private theorem n8501_0_0j6 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8501_0_0v (fun _ => activeSpan133) n8501_0_0t6
private theorem n8501_0_0j7 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t7
private theorem n8501_0_0j8 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t8
private theorem n8501_0_0j9 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8501_0_0v (by simp) n8501_0_0t9
private theorem n8501_0_0j4 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8501_valid endpointValue8502_valid endpointPass8501_4
private theorem n8501_0_0j10 : SpanFeatureComponent (atomOwner ⟨8501,by decide⟩) 133 (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8501_valid endpointValue8502_valid endpointPass8501_10
theorem atomReplay8501 : Numerics.SpanFeatureBounds (atomOwner ⟨8501,by decide⟩) (atomSpan ⟨8501,by decide⟩) (atomLeft ⟨8501,by decide⟩) (atomRight ⟨8501,by decide⟩) := by
  have hs : atomSpan ⟨8501,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8501,by decide⟩ = (⟨3791463067,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8501,by decide⟩ = (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8501_0_0j0
  · exact n8501_0_0j1
  · exact n8501_0_0j2
  · exact n8501_0_0j3
  · exact n8501_0_0j4
  · exact n8501_0_0j5
  · exact n8501_0_0j6
  · exact n8501_0_0j7
  · exact n8501_0_0j8
  · exact n8501_0_0j9
  · exact n8501_0_0j10
private theorem n8502_0_0j0 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t0
private theorem n8502_0_0j1 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t1
private theorem n8502_0_0j2 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t2
private theorem n8502_0_0j3 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t3
private theorem n8502_0_0j5 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t5
private theorem n8502_0_0j6 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8502_0_0v (fun _ => activeSpan133) n8502_0_0t6
private theorem n8502_0_0j7 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t7
private theorem n8502_0_0j8 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t8
private theorem n8502_0_0j9 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8502_0_0v (by simp) n8502_0_0t9
private theorem n8502_0_0j4 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8502_valid endpointValue8503_valid endpointPass8502_4
private theorem n8502_0_0j10 : SpanFeatureComponent (atomOwner ⟨8502,by decide⟩) 133 (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) (⟨17553363,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8502_valid endpointValue8503_valid endpointPass8502_10
theorem atomReplay8502 : Numerics.SpanFeatureBounds (atomOwner ⟨8502,by decide⟩) (atomSpan ⟨8502,by decide⟩) (atomLeft ⟨8502,by decide⟩) (atomRight ⟨8502,by decide⟩) := by
  have hs : atomSpan ⟨8502,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8502,by decide⟩ = (⟨30331958653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8502,by decide⟩ = (⟨17553363,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8502_0_0j0
  · exact n8502_0_0j1
  · exact n8502_0_0j2
  · exact n8502_0_0j3
  · exact n8502_0_0j4
  · exact n8502_0_0j5
  · exact n8502_0_0j6
  · exact n8502_0_0j7
  · exact n8502_0_0j8
  · exact n8502_0_0j9
  · exact n8502_0_0j10
private theorem n8503_0_0j0 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t0
private theorem n8503_0_0j1 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t1
private theorem n8503_0_0j2 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t2
private theorem n8503_0_0j3 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t3
private theorem n8503_0_0j5 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t5
private theorem n8503_0_0j6 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8503_0_0v (fun _ => activeSpan133) n8503_0_0t6
private theorem n8503_0_0j7 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t7
private theorem n8503_0_0j8 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t8
private theorem n8503_0_0j9 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8503_0_0v (by simp) n8503_0_0t9
private theorem n8503_0_0j4 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8503_valid endpointValue8504_valid endpointPass8503_4
private theorem n8503_0_0j10 : SpanFeatureComponent (atomOwner ⟨8503,by decide⟩) 133 (⟨17553363,26214400,by decide,by decide⟩ : ℚ) (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8503_valid endpointValue8504_valid endpointPass8503_10
theorem atomReplay8503 : Numerics.SpanFeatureBounds (atomOwner ⟨8503,by decide⟩) (atomSpan ⟨8503,by decide⟩) (atomLeft ⟨8503,by decide⟩) (atomRight ⟨8503,by decide⟩) := by
  have hs : atomSpan ⟨8503,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8503,by decide⟩ = (⟨17553363,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8503,by decide⟩ = (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8503_0_0j0
  · exact n8503_0_0j1
  · exact n8503_0_0j2
  · exact n8503_0_0j3
  · exact n8503_0_0j4
  · exact n8503_0_0j5
  · exact n8503_0_0j6
  · exact n8503_0_0j7
  · exact n8503_0_0j8
  · exact n8503_0_0j9
  · exact n8503_0_0j10
private theorem n8504_0_0j0 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t0
private theorem n8504_0_0j1 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t1
private theorem n8504_0_0j2 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t2
private theorem n8504_0_0j3 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t3
private theorem n8504_0_0j5 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t5
private theorem n8504_0_0j6 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8504_0_0v (fun _ => activeSpan133) n8504_0_0t6
private theorem n8504_0_0j7 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t7
private theorem n8504_0_0j8 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t8
private theorem n8504_0_0j9 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8504_0_0v (by simp) n8504_0_0t9
private theorem n8504_0_0j4 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8504_valid endpointValue8505_valid endpointPass8504_4
private theorem n8504_0_0j10 : SpanFeatureComponent (atomOwner ⟨8504,by decide⟩) 133 (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8504_valid endpointValue8505_valid endpointPass8504_10
theorem atomReplay8504 : Numerics.SpanFeatureBounds (atomOwner ⟨8504,by decide⟩) (atomSpan ⟨8504,by decide⟩) (atomLeft ⟨8504,by decide⟩) (atomRight ⟨8504,by decide⟩) := by
  have hs : atomSpan ⟨8504,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8504,by decide⟩ = (⟨30332462363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8504,by decide⟩ = (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8504_0_0j0
  · exact n8504_0_0j1
  · exact n8504_0_0j2
  · exact n8504_0_0j3
  · exact n8504_0_0j4
  · exact n8504_0_0j5
  · exact n8504_0_0j6
  · exact n8504_0_0j7
  · exact n8504_0_0j8
  · exact n8504_0_0j9
  · exact n8504_0_0j10
private theorem n8505_0_0j0 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t0
private theorem n8505_0_0j1 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t1
private theorem n8505_0_0j2 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t2
private theorem n8505_0_0j3 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t3
private theorem n8505_0_0j5 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t5
private theorem n8505_0_0j6 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8505_0_0v (fun _ => activeSpan133) n8505_0_0t6
private theorem n8505_0_0j7 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t7
private theorem n8505_0_0j8 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t8
private theorem n8505_0_0j9 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8505_0_0v (by simp) n8505_0_0t9
private theorem n8505_0_0j4 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8505_valid endpointValue8506_valid endpointPass8505_4
private theorem n8505_0_0j10 : SpanFeatureComponent (atomOwner ⟨8505,by decide⟩) 133 (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8505_valid endpointValue8506_valid endpointPass8505_10
theorem atomReplay8505 : Numerics.SpanFeatureBounds (atomOwner ⟨8505,by decide⟩) (atomSpan ⟨8505,by decide⟩) (atomLeft ⟨8505,by decide⟩) (atomRight ⟨8505,by decide⟩) := by
  have hs : atomSpan ⟨8505,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8505,by decide⟩ = (⟨3791588993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8505,by decide⟩ = (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8505_0_0j0
  · exact n8505_0_0j1
  · exact n8505_0_0j2
  · exact n8505_0_0j3
  · exact n8505_0_0j4
  · exact n8505_0_0j5
  · exact n8505_0_0j6
  · exact n8505_0_0j7
  · exact n8505_0_0j8
  · exact n8505_0_0j9
  · exact n8505_0_0j10
private theorem n8506_0_0j0 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t0
private theorem n8506_0_0j1 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t1
private theorem n8506_0_0j2 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t2
private theorem n8506_0_0j3 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t3
private theorem n8506_0_0j5 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t5
private theorem n8506_0_0j6 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8506_0_0v (fun _ => activeSpan133) n8506_0_0t6
private theorem n8506_0_0j7 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t7
private theorem n8506_0_0j8 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t8
private theorem n8506_0_0j9 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8506_0_0v (by simp) n8506_0_0t9
private theorem n8506_0_0j4 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8506_valid endpointValue8507_valid endpointPass8506_4
private theorem n8506_0_0j10 : SpanFeatureComponent (atomOwner ⟨8506,by decide⟩) 133 (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) (⟨452,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8506_valid endpointValue8507_valid endpointPass8506_10
theorem atomReplay8506 : Numerics.SpanFeatureBounds (atomOwner ⟨8506,by decide⟩) (atomSpan ⟨8506,by decide⟩) (atomLeft ⟨8506,by decide⟩) (atomRight ⟨8506,by decide⟩) := by
  have hs : atomSpan ⟨8506,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8506,by decide⟩ = (⟨1123442963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8506,by decide⟩ = (⟨452,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8506_0_0j0
  · exact n8506_0_0j1
  · exact n8506_0_0j2
  · exact n8506_0_0j3
  · exact n8506_0_0j4
  · exact n8506_0_0j5
  · exact n8506_0_0j6
  · exact n8506_0_0j7
  · exact n8506_0_0j8
  · exact n8506_0_0j9
  · exact n8506_0_0j10
private theorem n8507_0_0j0 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t0
private theorem n8507_0_0j1 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t1
private theorem n8507_0_0j2 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t2
private theorem n8507_0_0j3 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t3
private theorem n8507_0_0j5 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t5
private theorem n8507_0_0j6 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8507_0_0v (fun _ => activeSpan133) n8507_0_0t6
private theorem n8507_0_0j7 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t7
private theorem n8507_0_0j8 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t8
private theorem n8507_0_0j9 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8507_0_0v (by simp) n8507_0_0t9
private theorem n8507_0_0j4 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8507_valid endpointValue8508_valid endpointPass8507_4
private theorem n8507_0_0j10 : SpanFeatureComponent (atomOwner ⟨8507,by decide⟩) 133 (⟨452,675,by decide,by decide⟩ : ℚ) (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8507_valid endpointValue8508_valid endpointPass8507_10
theorem atomReplay8507 : Numerics.SpanFeatureBounds (atomOwner ⟨8507,by decide⟩) (atomSpan ⟨8507,by decide⟩) (atomLeft ⟨8507,by decide⟩) (atomRight ⟨8507,by decide⟩) := by
  have hs : atomSpan ⟨8507,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8507,by decide⟩ = (⟨452,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8507,by decide⟩ = (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8507_0_0j0
  · exact n8507_0_0j1
  · exact n8507_0_0j2
  · exact n8507_0_0j3
  · exact n8507_0_0j4
  · exact n8507_0_0j5
  · exact n8507_0_0j6
  · exact n8507_0_0j7
  · exact n8507_0_0j8
  · exact n8507_0_0j9
  · exact n8507_0_0j10
private theorem n8508_0_0j0 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t0
private theorem n8508_0_0j1 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t1
private theorem n8508_0_0j2 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t2
private theorem n8508_0_0j3 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t3
private theorem n8508_0_0j5 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t5
private theorem n8508_0_0j6 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8508_0_0v (fun _ => activeSpan133) n8508_0_0t6
private theorem n8508_0_0j7 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t7
private theorem n8508_0_0j8 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t8
private theorem n8508_0_0j9 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8508_0_0v (by simp) n8508_0_0t9
private theorem n8508_0_0j4 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8508_valid endpointValue8509_valid endpointPass8508_4
private theorem n8508_0_0j10 : SpanFeatureComponent (atomOwner ⟨8508,by decide⟩) 133 (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) (⟨140433773,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8508_valid endpointValue8509_valid endpointPass8508_10
theorem atomReplay8508 : Numerics.SpanFeatureBounds (atomOwner ⟨8508,by decide⟩) (atomSpan ⟨8508,by decide⟩) (atomLeft ⟨8508,by decide⟩) (atomRight ⟨8508,by decide⟩) := by
  have hs : atomSpan ⟨8508,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8508,by decide⟩ = (⟨30333451519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8508,by decide⟩ = (⟨140433773,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8508_0_0j0
  · exact n8508_0_0j1
  · exact n8508_0_0j2
  · exact n8508_0_0j3
  · exact n8508_0_0j4
  · exact n8508_0_0j5
  · exact n8508_0_0j6
  · exact n8508_0_0j7
  · exact n8508_0_0j8
  · exact n8508_0_0j9
  · exact n8508_0_0j10
private theorem n8509_0_0j0 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t0
private theorem n8509_0_0j1 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t1
private theorem n8509_0_0j2 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t2
private theorem n8509_0_0j3 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t3
private theorem n8509_0_0j5 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t5
private theorem n8509_0_0j6 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8509_0_0v (fun _ => activeSpan133) n8509_0_0t6
private theorem n8509_0_0j7 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t7
private theorem n8509_0_0j8 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t8
private theorem n8509_0_0j9 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8509_0_0v (by simp) n8509_0_0t9
private theorem n8509_0_0j4 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8509_valid endpointValue8510_valid endpointPass8509_4
private theorem n8509_0_0j10 : SpanFeatureComponent (atomOwner ⟨8509,by decide⟩) 133 (⟨140433773,209715200,by decide,by decide⟩ : ℚ) (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8509_valid endpointValue8510_valid endpointPass8509_10
theorem atomReplay8509 : Numerics.SpanFeatureBounds (atomOwner ⟨8509,by decide⟩) (atomSpan ⟨8509,by decide⟩) (atomLeft ⟨8509,by decide⟩) (atomRight ⟨8509,by decide⟩) := by
  have hs : atomSpan ⟨8509,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8509,by decide⟩ = (⟨140433773,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8509,by decide⟩ = (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8509_0_0j0
  · exact n8509_0_0j1
  · exact n8509_0_0j2
  · exact n8509_0_0j3
  · exact n8509_0_0j4
  · exact n8509_0_0j5
  · exact n8509_0_0j6
  · exact n8509_0_0j7
  · exact n8509_0_0j8
  · exact n8509_0_0j9
  · exact n8509_0_0j10
private theorem n8510_0_0j0 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t0
private theorem n8510_0_0j1 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t1
private theorem n8510_0_0j2 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t2
private theorem n8510_0_0j3 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t3
private theorem n8510_0_0j5 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t5
private theorem n8510_0_0j6 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8510_0_0v (fun _ => activeSpan133) n8510_0_0t6
private theorem n8510_0_0j7 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t7
private theorem n8510_0_0j8 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t8
private theorem n8510_0_0j9 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8510_0_0v (by simp) n8510_0_0t9
private theorem n8510_0_0j4 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8510_valid endpointValue8511_valid endpointPass8510_4
private theorem n8510_0_0j10 : SpanFeatureComponent (atomOwner ⟨8510,by decide⟩) 133 (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) (⟨473971519,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8510_valid endpointValue8511_valid endpointPass8510_10
theorem atomReplay8510 : Numerics.SpanFeatureBounds (atomOwner ⟨8510,by decide⟩) (atomSpan ⟨8510,by decide⟩) (atomLeft ⟨8510,by decide⟩) (atomRight ⟨8510,by decide⟩) := by
  have hs : atomSpan ⟨8510,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8510,by decide⟩ = (⟨30333936869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8510,by decide⟩ = (⟨473971519,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8510_0_0j0
  · exact n8510_0_0j1
  · exact n8510_0_0j2
  · exact n8510_0_0j3
  · exact n8510_0_0j4
  · exact n8510_0_0j5
  · exact n8510_0_0j6
  · exact n8510_0_0j7
  · exact n8510_0_0j8
  · exact n8510_0_0j9
  · exact n8510_0_0j10
private theorem n8511_0_0j0 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t0
private theorem n8511_0_0j1 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t1
private theorem n8511_0_0j2 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t2
private theorem n8511_0_0j3 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t3
private theorem n8511_0_0j5 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t5
private theorem n8511_0_0j6 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8511_0_0v (fun _ => activeSpan133) n8511_0_0t6
private theorem n8511_0_0j7 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t7
private theorem n8511_0_0j8 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t8
private theorem n8511_0_0j9 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8511_0_0v (by simp) n8511_0_0t9
private theorem n8511_0_0j4 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8511_valid endpointValue8512_valid endpointPass8511_4
private theorem n8511_0_0j10 : SpanFeatureComponent (atomOwner ⟨8511,by decide⟩) 133 (⟨473971519,707788800,by decide,by decide⟩ : ℚ) (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8511_valid endpointValue8512_valid endpointPass8511_10
theorem atomReplay8511 : Numerics.SpanFeatureBounds (atomOwner ⟨8511,by decide⟩) (atomSpan ⟨8511,by decide⟩) (atomLeft ⟨8511,by decide⟩) (atomRight ⟨8511,by decide⟩) := by
  have hs : atomSpan ⟨8511,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8511,by decide⟩ = (⟨473971519,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8511,by decide⟩ = (⟨1123496889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8511_0_0j0
  · exact n8511_0_0j1
  · exact n8511_0_0j2
  · exact n8511_0_0j3
  · exact n8511_0_0j4
  · exact n8511_0_0j5
  · exact n8511_0_0j6
  · exact n8511_0_0j7
  · exact n8511_0_0j8
  · exact n8511_0_0j9
  · exact n8511_0_0j10

theorem replayPart265 : CoversIndices AtomReplayed 8480 8512 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8480 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8480
  · intro h
    exact atomReplay8481
  · intro h
    exact atomReplay8482
  · intro h
    exact atomReplay8483
  · intro h
    exact atomReplay8484
  · intro h
    exact atomReplay8485
  · intro h
    exact atomReplay8486
  · intro h
    exact atomReplay8487
  · intro h
    exact atomReplay8488
  · intro h
    exact atomReplay8489
  · intro h
    exact atomReplay8490
  · intro h
    exact atomReplay8491
  · intro h
    exact atomReplay8492
  · intro h
    exact atomReplay8493
  · intro h
    exact atomReplay8494
  · intro h
    exact atomReplay8495
  · intro h
    exact atomReplay8496
  · intro h
    exact atomReplay8497
  · intro h
    exact atomReplay8498
  · intro h
    exact atomReplay8499
  · intro h
    exact atomReplay8500
  · intro h
    exact atomReplay8501
  · intro h
    exact atomReplay8502
  · intro h
    exact atomReplay8503
  · intro h
    exact atomReplay8504
  · intro h
    exact atomReplay8505
  · intro h
    exact atomReplay8506
  · intro h
    exact atomReplay8507
  · intro h
    exact atomReplay8508
  · intro h
    exact atomReplay8509
  · intro h
    exact atomReplay8510
  · intro h
    exact atomReplay8511
end Frankl.CertificateFeature
