import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part121
import Frankl.CertificateFeatureReplay.Part119
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3872_0_0j0 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t0
private theorem n3872_0_0j1 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t1
private theorem n3872_0_0j2 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t2
private theorem n3872_0_0j3 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t3
private theorem n3872_0_0j5 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t5
private theorem n3872_0_0j6 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3872_0_0v (fun _ => activeSpan126) n3872_0_0t6
private theorem n3872_0_0j7 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t7
private theorem n3872_0_0j8 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t8
private theorem n3872_0_0j9 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3872_0_0v (by simp) n3872_0_0t9
private theorem n3872_0_0j4 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3872_valid endpointValue3873_valid endpointPass3872_4
private theorem n3872_0_0j10 : SpanFeatureComponent (atomOwner ⟨3872,by decide⟩) 126 (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) (⟨2071809,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3872_valid endpointValue3873_valid endpointPass3872_10
theorem atomReplay3872 : Numerics.SpanFeatureBounds (atomOwner ⟨3872,by decide⟩) (atomSpan ⟨3872,by decide⟩) (atomLeft ⟨3872,by decide⟩) (atomRight ⟨3872,by decide⟩) := by
  have hs : atomSpan ⟨3872,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3872,by decide⟩ = (⟨28640247049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3872,by decide⟩ = (⟨2071809,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3872_0_0j0
  · exact n3872_0_0j1
  · exact n3872_0_0j2
  · exact n3872_0_0j3
  · exact n3872_0_0j4
  · exact n3872_0_0j5
  · exact n3872_0_0j6
  · exact n3872_0_0j7
  · exact n3872_0_0j8
  · exact n3872_0_0j9
  · exact n3872_0_0j10
private theorem n3873_0_0j0 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t0
private theorem n3873_0_0j1 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t1
private theorem n3873_0_0j2 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t2
private theorem n3873_0_0j3 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t3
private theorem n3873_0_0j5 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t5
private theorem n3873_0_0j6 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3873_0_0v (fun _ => activeSpan126) n3873_0_0t6
private theorem n3873_0_0j7 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t7
private theorem n3873_0_0j8 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t8
private theorem n3873_0_0j9 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3873_0_0v (by simp) n3873_0_0t9
private theorem n3873_0_0j4 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3873_valid endpointValue3874_valid endpointPass3873_4
private theorem n3873_0_0j10 : SpanFeatureComponent (atomOwner ⟨3873,by decide⟩) 126 (⟨2071809,3276800,by decide,by decide⟩ : ℚ) (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3873_valid endpointValue3874_valid endpointPass3873_10
theorem atomReplay3873 : Numerics.SpanFeatureBounds (atomOwner ⟨3873,by decide⟩) (atomSpan ⟨3873,by decide⟩) (atomLeft ⟨3873,by decide⟩) (atomRight ⟨3873,by decide⟩) := by
  have hs : atomSpan ⟨3873,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3873,by decide⟩ = (⟨2071809,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3873,by decide⟩ = (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3873_0_0j0
  · exact n3873_0_0j1
  · exact n3873_0_0j2
  · exact n3873_0_0j3
  · exact n3873_0_0j4
  · exact n3873_0_0j5
  · exact n3873_0_0j6
  · exact n3873_0_0j7
  · exact n3873_0_0j8
  · exact n3873_0_0j9
  · exact n3873_0_0j10
private theorem n3874_0_0j0 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t0
private theorem n3874_0_0j1 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t1
private theorem n3874_0_0j2 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t2
private theorem n3874_0_0j3 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t3
private theorem n3874_0_0j5 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t5
private theorem n3874_0_0j6 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3874_0_0v (fun _ => activeSpan126) n3874_0_0t6
private theorem n3874_0_0j7 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t7
private theorem n3874_0_0j8 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t8
private theorem n3874_0_0j9 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3874_0_0v (by simp) n3874_0_0t9
private theorem n3874_0_0j4 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3874_valid endpointValue3875_valid endpointPass3874_4
private theorem n3874_0_0j10 : SpanFeatureComponent (atomOwner ⟨3874,by decide⟩) 126 (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3874_valid endpointValue3875_valid endpointPass3874_10
theorem atomReplay3874 : Numerics.SpanFeatureBounds (atomOwner ⟨3874,by decide⟩) (atomSpan ⟨3874,by decide⟩) (atomLeft ⟨3874,by decide⟩) (atomRight ⟨3874,by decide⟩) := by
  have hs : atomSpan ⟨3874,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3874,by decide⟩ = (⟨28641128327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3874,by decide⟩ = (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3874_0_0j0
  · exact n3874_0_0j1
  · exact n3874_0_0j2
  · exact n3874_0_0j3
  · exact n3874_0_0j4
  · exact n3874_0_0j5
  · exact n3874_0_0j6
  · exact n3874_0_0j7
  · exact n3874_0_0j8
  · exact n3874_0_0j9
  · exact n3874_0_0j10
private theorem n3875_0_0j0 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t0
private theorem n3875_0_0j1 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t1
private theorem n3875_0_0j2 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t2
private theorem n3875_0_0j3 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t3
private theorem n3875_0_0j5 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t5
private theorem n3875_0_0j6 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3875_0_0v (fun _ => activeSpan126) n3875_0_0t6
private theorem n3875_0_0j7 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t7
private theorem n3875_0_0j8 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t8
private theorem n3875_0_0j9 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3875_0_0v (by simp) n3875_0_0t9
private theorem n3875_0_0j4 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3875_valid endpointValue3876_valid endpointPass3875_4
private theorem n3875_0_0j10 : SpanFeatureComponent (atomOwner ⟨3875,by decide⟩) 126 (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3875_valid endpointValue3876_valid endpointPass3875_10
theorem atomReplay3875 : Numerics.SpanFeatureBounds (atomOwner ⟨3875,by decide⟩) (atomSpan ⟨3875,by decide⟩) (atomLeft ⟨3875,by decide⟩) (atomRight ⟨3875,by decide⟩) := by
  have hs : atomSpan ⟨3875,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3875,by decide⟩ = (⟨3580196147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3875,by decide⟩ = (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3875_0_0j0
  · exact n3875_0_0j1
  · exact n3875_0_0j2
  · exact n3875_0_0j3
  · exact n3875_0_0j4
  · exact n3875_0_0j5
  · exact n3875_0_0j6
  · exact n3875_0_0j7
  · exact n3875_0_0j8
  · exact n3875_0_0j9
  · exact n3875_0_0j10
private theorem n3876_0_0j0 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t0
private theorem n3876_0_0j1 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t1
private theorem n3876_0_0j2 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t2
private theorem n3876_0_0j3 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t3
private theorem n3876_0_0j5 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t5
private theorem n3876_0_0j6 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3876_0_0v (fun _ => activeSpan126) n3876_0_0t6
private theorem n3876_0_0j7 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t7
private theorem n3876_0_0j8 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t8
private theorem n3876_0_0j9 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3876_0_0v (by simp) n3876_0_0t9
private theorem n3876_0_0j4 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3876_valid endpointValue3877_valid endpointPass3876_4
private theorem n3876_0_0j10 : SpanFeatureComponent (atomOwner ⟨3876,by decide⟩) 126 (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) (⟨447538301,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3876_valid endpointValue3877_valid endpointPass3876_10
theorem atomReplay3876 : Numerics.SpanFeatureBounds (atomOwner ⟨3876,by decide⟩) (atomSpan ⟨3876,by decide⟩) (atomLeft ⟨3876,by decide⟩) (atomRight ⟨3876,by decide⟩) := by
  have hs : atomSpan ⟨3876,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3876,by decide⟩ = (⟨1060815191,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3876,by decide⟩ = (⟨447538301,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3876_0_0j0
  · exact n3876_0_0j1
  · exact n3876_0_0j2
  · exact n3876_0_0j3
  · exact n3876_0_0j4
  · exact n3876_0_0j5
  · exact n3876_0_0j6
  · exact n3876_0_0j7
  · exact n3876_0_0j8
  · exact n3876_0_0j9
  · exact n3876_0_0j10
private theorem n3877_0_0j0 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t0
private theorem n3877_0_0j1 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t1
private theorem n3877_0_0j2 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t2
private theorem n3877_0_0j3 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t3
private theorem n3877_0_0j5 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t5
private theorem n3877_0_0j6 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3877_0_0v (fun _ => activeSpan126) n3877_0_0t6
private theorem n3877_0_0j7 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t7
private theorem n3877_0_0j8 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t8
private theorem n3877_0_0j9 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3877_0_0v (by simp) n3877_0_0t9
private theorem n3877_0_0j4 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3877_valid endpointValue3878_valid endpointPass3877_4
private theorem n3877_0_0j10 : SpanFeatureComponent (atomOwner ⟨3877,by decide⟩) 126 (⟨447538301,707788800,by decide,by decide⟩ : ℚ) (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3877_valid endpointValue3878_valid endpointPass3877_10
theorem atomReplay3877 : Numerics.SpanFeatureBounds (atomOwner ⟨3877,by decide⟩) (atomSpan ⟨3877,by decide⟩) (atomLeft ⟨3877,by decide⟩) (atomRight ⟨3877,by decide⟩) := by
  have hs : atomSpan ⟨3877,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3877,by decide⟩ = (⟨447538301,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3877,by decide⟩ = (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3877_0_0j0
  · exact n3877_0_0j1
  · exact n3877_0_0j2
  · exact n3877_0_0j3
  · exact n3877_0_0j4
  · exact n3877_0_0j5
  · exact n3877_0_0j6
  · exact n3877_0_0j7
  · exact n3877_0_0j8
  · exact n3877_0_0j9
  · exact n3877_0_0j10
private theorem n3878_0_0j0 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t0
private theorem n3878_0_0j1 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t1
private theorem n3878_0_0j2 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t2
private theorem n3878_0_0j3 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t3
private theorem n3878_0_0j5 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t5
private theorem n3878_0_0j6 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3878_0_0v (fun _ => activeSpan126) n3878_0_0t6
private theorem n3878_0_0j7 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t7
private theorem n3878_0_0j8 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t8
private theorem n3878_0_0j9 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3878_0_0v (by simp) n3878_0_0t9
private theorem n3878_0_0j4 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3878_valid endpointValue3879_valid endpointPass3878_4
private theorem n3878_0_0j10 : SpanFeatureComponent (atomOwner ⟨3878,by decide⟩) 126 (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) (⟨132608027,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3878_valid endpointValue3879_valid endpointPass3878_10
theorem atomReplay3878 : Numerics.SpanFeatureBounds (atomOwner ⟨3878,by decide⟩) (atomSpan ⟨3878,by decide⟩) (atomLeft ⟨3878,by decide⟩) (atomRight ⟨3878,by decide⟩) := by
  have hs : atomSpan ⟨3878,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3878,by decide⟩ = (⟨28642892491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3878,by decide⟩ = (⟨132608027,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3878_0_0j0
  · exact n3878_0_0j1
  · exact n3878_0_0j2
  · exact n3878_0_0j3
  · exact n3878_0_0j4
  · exact n3878_0_0j5
  · exact n3878_0_0j6
  · exact n3878_0_0j7
  · exact n3878_0_0j8
  · exact n3878_0_0j9
  · exact n3878_0_0j10
private theorem n3879_0_0j0 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t0
private theorem n3879_0_0j1 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t1
private theorem n3879_0_0j2 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t2
private theorem n3879_0_0j3 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t3
private theorem n3879_0_0j5 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t5
private theorem n3879_0_0j6 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3879_0_0v (fun _ => activeSpan126) n3879_0_0t6
private theorem n3879_0_0j7 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t7
private theorem n3879_0_0j8 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t8
private theorem n3879_0_0j9 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3879_0_0v (by simp) n3879_0_0t9
private theorem n3879_0_0j4 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3879_valid endpointValue3880_valid endpointPass3879_4
private theorem n3879_0_0j10 : SpanFeatureComponent (atomOwner ⟨3879,by decide⟩) 126 (⟨132608027,209715200,by decide,by decide⟩ : ℚ) (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3879_valid endpointValue3880_valid endpointPass3879_10
theorem atomReplay3879 : Numerics.SpanFeatureBounds (atomOwner ⟨3879,by decide⟩) (atomSpan ⟨3879,by decide⟩) (atomLeft ⟨3879,by decide⟩) (atomRight ⟨3879,by decide⟩) := by
  have hs : atomSpan ⟨3879,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3879,by decide⟩ = (⟨132608027,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3879,by decide⟩ = (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3879_0_0j0
  · exact n3879_0_0j1
  · exact n3879_0_0j2
  · exact n3879_0_0j3
  · exact n3879_0_0j4
  · exact n3879_0_0j5
  · exact n3879_0_0j6
  · exact n3879_0_0j7
  · exact n3879_0_0j8
  · exact n3879_0_0j9
  · exact n3879_0_0j10
private theorem n3880_0_0j0 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t0
private theorem n3880_0_0j1 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t1
private theorem n3880_0_0j2 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t2
private theorem n3880_0_0j3 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t3
private theorem n3880_0_0j5 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t5
private theorem n3880_0_0j6 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3880_0_0v (fun _ => activeSpan126) n3880_0_0t6
private theorem n3880_0_0j7 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t7
private theorem n3880_0_0j8 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t8
private theorem n3880_0_0j9 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3880_0_0v (by simp) n3880_0_0t9
private theorem n3880_0_0j4 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3880_valid endpointValue3881_valid endpointPass3880_4
private theorem n3880_0_0j10 : SpanFeatureComponent (atomOwner ⟨3880,by decide⟩) 126 (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) (⟨6993217,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3880_valid endpointValue3881_valid endpointPass3880_10
theorem atomReplay3880 : Numerics.SpanFeatureBounds (atomOwner ⟨3880,by decide⟩) (atomSpan ⟨3880,by decide⟩) (atomLeft ⟨3880,by decide⟩) (atomRight ⟨3880,by decide⟩) := by
  have hs : atomSpan ⟨3880,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3880,by decide⟩ = (⟨28643775281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3880,by decide⟩ = (⟨6993217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3880_0_0j0
  · exact n3880_0_0j1
  · exact n3880_0_0j2
  · exact n3880_0_0j3
  · exact n3880_0_0j4
  · exact n3880_0_0j5
  · exact n3880_0_0j6
  · exact n3880_0_0j7
  · exact n3880_0_0j8
  · exact n3880_0_0j9
  · exact n3880_0_0j10
private theorem n3881_0_0j0 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t0
private theorem n3881_0_0j1 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t1
private theorem n3881_0_0j2 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t2
private theorem n3881_0_0j3 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t3
private theorem n3881_0_0j5 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t5
private theorem n3881_0_0j6 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3881_0_0v (fun _ => activeSpan126) n3881_0_0t6
private theorem n3881_0_0j7 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t7
private theorem n3881_0_0j8 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t8
private theorem n3881_0_0j9 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3881_0_0v (by simp) n3881_0_0t9
private theorem n3881_0_0j4 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3881_valid endpointValue3882_valid endpointPass3881_4
private theorem n3881_0_0j10 : SpanFeatureComponent (atomOwner ⟨3881,by decide⟩) 126 (⟨6993217,11059200,by decide,by decide⟩ : ℚ) (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3881_valid endpointValue3882_valid endpointPass3881_10
theorem atomReplay3881 : Numerics.SpanFeatureBounds (atomOwner ⟨3881,by decide⟩) (atomSpan ⟨3881,by decide⟩) (atomLeft ⟨3881,by decide⟩) (atomRight ⟨3881,by decide⟩) := by
  have hs : atomSpan ⟨3881,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3881,by decide⟩ = (⟨6993217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3881,by decide⟩ = (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3881_0_0j0
  · exact n3881_0_0j1
  · exact n3881_0_0j2
  · exact n3881_0_0j3
  · exact n3881_0_0j4
  · exact n3881_0_0j5
  · exact n3881_0_0j6
  · exact n3881_0_0j7
  · exact n3881_0_0j8
  · exact n3881_0_0j9
  · exact n3881_0_0j10
private theorem n3882_0_0j0 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t0
private theorem n3882_0_0j1 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t1
private theorem n3882_0_0j2 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t2
private theorem n3882_0_0j3 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t3
private theorem n3882_0_0j5 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t5
private theorem n3882_0_0j6 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3882_0_0v (fun _ => activeSpan126) n3882_0_0t6
private theorem n3882_0_0j7 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t7
private theorem n3882_0_0j8 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t8
private theorem n3882_0_0j9 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3882_0_0v (by simp) n3882_0_0t9
private theorem n3882_0_0j4 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3882_valid endpointValue3883_valid endpointPass3882_4
private theorem n3882_0_0j10 : SpanFeatureComponent (atomOwner ⟨3882,by decide⟩) 126 (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3882_valid endpointValue3883_valid endpointPass3882_10
theorem atomReplay3882 : Numerics.SpanFeatureBounds (atomOwner ⟨3882,by decide⟩) (atomSpan ⟨3882,by decide⟩) (atomLeft ⟨3882,by decide⟩) (atomRight ⟨3882,by decide⟩) := by
  have hs : atomSpan ⟨3882,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3882,by decide⟩ = (⟨1060913277,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3882,by decide⟩ = (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3882_0_0j0
  · exact n3882_0_0j1
  · exact n3882_0_0j2
  · exact n3882_0_0j3
  · exact n3882_0_0j4
  · exact n3882_0_0j5
  · exact n3882_0_0j6
  · exact n3882_0_0j7
  · exact n3882_0_0j8
  · exact n3882_0_0j9
  · exact n3882_0_0j10
private theorem n3883_0_0j0 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t0
private theorem n3883_0_0j1 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t1
private theorem n3883_0_0j2 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t2
private theorem n3883_0_0j3 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t3
private theorem n3883_0_0j5 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t5
private theorem n3883_0_0j6 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3883_0_0v (fun _ => activeSpan126) n3883_0_0t6
private theorem n3883_0_0j7 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t7
private theorem n3883_0_0j8 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t8
private theorem n3883_0_0j9 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3883_0_0v (by simp) n3883_0_0t9
private theorem n3883_0_0j4 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3883_valid endpointValue3884_valid endpointPass3883_4
private theorem n3883_0_0j10 : SpanFeatureComponent (atomOwner ⟨3883,by decide⟩) 126 (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3883_valid endpointValue3884_valid endpointPass3883_10
theorem atomReplay3883 : Numerics.SpanFeatureBounds (atomOwner ⟨3883,by decide⟩) (atomSpan ⟨3883,by decide⟩) (atomLeft ⟨3883,by decide⟩) (atomRight ⟨3883,by decide⟩) := by
  have hs : atomSpan ⟨3883,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3883,by decide⟩ = (⟨3580637527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3883,by decide⟩ = (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3883_0_0j0
  · exact n3883_0_0j1
  · exact n3883_0_0j2
  · exact n3883_0_0j3
  · exact n3883_0_0j4
  · exact n3883_0_0j5
  · exact n3883_0_0j6
  · exact n3883_0_0j7
  · exact n3883_0_0j8
  · exact n3883_0_0j9
  · exact n3883_0_0j10
private theorem n3884_0_0j0 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t0
private theorem n3884_0_0j1 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t1
private theorem n3884_0_0j2 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t2
private theorem n3884_0_0j3 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t3
private theorem n3884_0_0j5 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t5
private theorem n3884_0_0j6 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3884_0_0v (fun _ => activeSpan126) n3884_0_0t6
private theorem n3884_0_0j7 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t7
private theorem n3884_0_0j8 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t8
private theorem n3884_0_0j9 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3884_0_0v (by simp) n3884_0_0t9
private theorem n3884_0_0j4 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3884_valid endpointValue3885_valid endpointPass3884_4
private theorem n3884_0_0j10 : SpanFeatureComponent (atomOwner ⟨3884,by decide⟩) 126 (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) (⟨16577537,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3884_valid endpointValue3885_valid endpointPass3884_10
theorem atomReplay3884 : Numerics.SpanFeatureBounds (atomOwner ⟨3884,by decide⟩) (atomSpan ⟨3884,by decide⟩) (atomLeft ⟨3884,by decide⟩) (atomRight ⟨3884,by decide⟩) := by
  have hs : atomSpan ⟨3884,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3884,by decide⟩ = (⟨28645542037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3884,by decide⟩ = (⟨16577537,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3884_0_0j0
  · exact n3884_0_0j1
  · exact n3884_0_0j2
  · exact n3884_0_0j3
  · exact n3884_0_0j4
  · exact n3884_0_0j5
  · exact n3884_0_0j6
  · exact n3884_0_0j7
  · exact n3884_0_0j8
  · exact n3884_0_0j9
  · exact n3884_0_0j10
private theorem n3885_0_0j0 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t0
private theorem n3885_0_0j1 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t1
private theorem n3885_0_0j2 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t2
private theorem n3885_0_0j3 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t3
private theorem n3885_0_0j5 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t5
private theorem n3885_0_0j6 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3885_0_0v (fun _ => activeSpan126) n3885_0_0t6
private theorem n3885_0_0j7 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t7
private theorem n3885_0_0j8 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t8
private theorem n3885_0_0j9 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3885_0_0v (by simp) n3885_0_0t9
private theorem n3885_0_0j4 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3885_valid endpointValue3886_valid endpointPass3885_4
private theorem n3885_0_0j10 : SpanFeatureComponent (atomOwner ⟨3885,by decide⟩) 126 (⟨16577537,26214400,by decide,by decide⟩ : ℚ) (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3885_valid endpointValue3886_valid endpointPass3885_10
theorem atomReplay3885 : Numerics.SpanFeatureBounds (atomOwner ⟨3885,by decide⟩) (atomSpan ⟨3885,by decide⟩) (atomLeft ⟨3885,by decide⟩) (atomRight ⟨3885,by decide⟩) := by
  have hs : atomSpan ⟨3885,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3885,by decide⟩ = (⟨16577537,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3885,by decide⟩ = (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3885_0_0j0
  · exact n3885_0_0j1
  · exact n3885_0_0j2
  · exact n3885_0_0j3
  · exact n3885_0_0j4
  · exact n3885_0_0j5
  · exact n3885_0_0j6
  · exact n3885_0_0j7
  · exact n3885_0_0j8
  · exact n3885_0_0j9
  · exact n3885_0_0j10
private theorem n3886_0_0j0 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t0
private theorem n3886_0_0j1 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t1
private theorem n3886_0_0j2 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t2
private theorem n3886_0_0j3 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t3
private theorem n3886_0_0j5 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t5
private theorem n3886_0_0j6 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3886_0_0v (fun _ => activeSpan126) n3886_0_0t6
private theorem n3886_0_0j7 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t7
private theorem n3886_0_0j8 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t8
private theorem n3886_0_0j9 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3886_0_0v (by simp) n3886_0_0t9
private theorem n3886_0_0j4 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3886_valid endpointValue3887_valid endpointPass3886_4
private theorem n3886_0_0j10 : SpanFeatureComponent (atomOwner ⟨3886,by decide⟩) 126 (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3886_valid endpointValue3887_valid endpointPass3886_10
theorem atomReplay3886 : Numerics.SpanFeatureBounds (atomOwner ⟨3886,by decide⟩) (atomSpan ⟨3886,by decide⟩) (atomLeft ⟨3886,by decide⟩) (atomRight ⟨3886,by decide⟩) := by
  have hs : atomSpan ⟨3886,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3886,by decide⟩ = (⟨28646425907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3886,by decide⟩ = (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3886_0_0j0
  · exact n3886_0_0j1
  · exact n3886_0_0j2
  · exact n3886_0_0j3
  · exact n3886_0_0j4
  · exact n3886_0_0j5
  · exact n3886_0_0j6
  · exact n3886_0_0j7
  · exact n3886_0_0j8
  · exact n3886_0_0j9
  · exact n3886_0_0j10
private theorem n3887_0_0j0 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t0
private theorem n3887_0_0j1 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t1
private theorem n3887_0_0j2 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t2
private theorem n3887_0_0j3 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t3
private theorem n3887_0_0j5 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t5
private theorem n3887_0_0j6 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3887_0_0v (fun _ => activeSpan126) n3887_0_0t6
private theorem n3887_0_0j7 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t7
private theorem n3887_0_0j8 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t8
private theorem n3887_0_0j9 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3887_0_0v (by simp) n3887_0_0t9
private theorem n3887_0_0j4 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3887_valid endpointValue3888_valid endpointPass3887_4
private theorem n3887_0_0j10 : SpanFeatureComponent (atomOwner ⟨3887,by decide⟩) 126 (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3887_valid endpointValue3888_valid endpointPass3887_10
theorem atomReplay3887 : Numerics.SpanFeatureBounds (atomOwner ⟨3887,by decide⟩) (atomSpan ⟨3887,by decide⟩) (atomLeft ⟨3887,by decide⟩) (atomRight ⟨3887,by decide⟩) := by
  have hs : atomSpan ⟨3887,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3887,by decide⟩ = (⟨3580858493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3887,by decide⟩ = (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3887_0_0j0
  · exact n3887_0_0j1
  · exact n3887_0_0j2
  · exact n3887_0_0j3
  · exact n3887_0_0j4
  · exact n3887_0_0j5
  · exact n3887_0_0j6
  · exact n3887_0_0j7
  · exact n3887_0_0j8
  · exact n3887_0_0j9
  · exact n3887_0_0j10
private theorem n3888_0_0j0 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t0
private theorem n3888_0_0j1 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t1
private theorem n3888_0_0j2 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t2
private theorem n3888_0_0j3 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t3
private theorem n3888_0_0j5 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t5
private theorem n3888_0_0j6 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3888_0_0v (fun _ => activeSpan126) n3888_0_0t6
private theorem n3888_0_0j7 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t7
private theorem n3888_0_0j8 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t8
private theorem n3888_0_0j9 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3888_0_0v (by simp) n3888_0_0t9
private theorem n3888_0_0j4 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3888_valid endpointValue3889_valid endpointPass3888_4
private theorem n3888_0_0j10 : SpanFeatureComponent (atomOwner ⟨3888,by decide⟩) 126 (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) (⟨55952641,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3888_valid endpointValue3889_valid endpointPass3888_10
theorem atomReplay3888 : Numerics.SpanFeatureBounds (atomOwner ⟨3888,by decide⟩) (atomSpan ⟨3888,by decide⟩) (atomLeft ⟨3888,by decide⟩) (atomRight ⟨3888,by decide⟩) := by
  have hs : atomSpan ⟨3888,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3888,by decide⟩ = (⟨1061011483,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3888,by decide⟩ = (⟨55952641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3888_0_0j0
  · exact n3888_0_0j1
  · exact n3888_0_0j2
  · exact n3888_0_0j3
  · exact n3888_0_0j4
  · exact n3888_0_0j5
  · exact n3888_0_0j6
  · exact n3888_0_0j7
  · exact n3888_0_0j8
  · exact n3888_0_0j9
  · exact n3888_0_0j10
private theorem n3889_0_0j0 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t0
private theorem n3889_0_0j1 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t1
private theorem n3889_0_0j2 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t2
private theorem n3889_0_0j3 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t3
private theorem n3889_0_0j5 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t5
private theorem n3889_0_0j6 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3889_0_0v (fun _ => activeSpan126) n3889_0_0t6
private theorem n3889_0_0j7 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t7
private theorem n3889_0_0j8 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t8
private theorem n3889_0_0j9 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3889_0_0v (by simp) n3889_0_0t9
private theorem n3889_0_0j4 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3889_valid endpointValue3890_valid endpointPass3889_4
private theorem n3889_0_0j10 : SpanFeatureComponent (atomOwner ⟨3889,by decide⟩) 126 (⟨55952641,88473600,by decide,by decide⟩ : ℚ) (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3889_valid endpointValue3890_valid endpointPass3889_10
theorem atomReplay3889 : Numerics.SpanFeatureBounds (atomOwner ⟨3889,by decide⟩) (atomSpan ⟨3889,by decide⟩) (atomLeft ⟨3889,by decide⟩) (atomRight ⟨3889,by decide⟩) := by
  have hs : atomSpan ⟨3889,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3889,by decide⟩ = (⟨55952641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3889,by decide⟩ = (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3889_0_0j0
  · exact n3889_0_0j1
  · exact n3889_0_0j2
  · exact n3889_0_0j3
  · exact n3889_0_0j4
  · exact n3889_0_0j5
  · exact n3889_0_0j6
  · exact n3889_0_0j7
  · exact n3889_0_0j8
  · exact n3889_0_0j9
  · exact n3889_0_0j10
private theorem n3890_0_0j0 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t0
private theorem n3890_0_0j1 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t1
private theorem n3890_0_0j2 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t2
private theorem n3890_0_0j3 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t3
private theorem n3890_0_0j5 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t5
private theorem n3890_0_0j6 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3890_0_0v (fun _ => activeSpan126) n3890_0_0t6
private theorem n3890_0_0j7 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t7
private theorem n3890_0_0j8 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t8
private theorem n3890_0_0j9 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3890_0_0v (by simp) n3890_0_0t9
private theorem n3890_0_0j4 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3890_valid endpointValue3891_valid endpointPass3890_4
private theorem n3890_0_0j10 : SpanFeatureComponent (atomOwner ⟨3890,by decide⟩) 126 (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) (⟨132632577,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3890_valid endpointValue3891_valid endpointPass3890_10
theorem atomReplay3890 : Numerics.SpanFeatureBounds (atomOwner ⟨3890,by decide⟩) (atomSpan ⟨3890,by decide⟩) (atomLeft ⟨3890,by decide⟩) (atomRight ⟨3890,by decide⟩) := by
  have hs : atomSpan ⟨3890,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3890,by decide⟩ = (⟨28648194391,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3890,by decide⟩ = (⟨132632577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3890_0_0j0
  · exact n3890_0_0j1
  · exact n3890_0_0j2
  · exact n3890_0_0j3
  · exact n3890_0_0j4
  · exact n3890_0_0j5
  · exact n3890_0_0j6
  · exact n3890_0_0j7
  · exact n3890_0_0j8
  · exact n3890_0_0j9
  · exact n3890_0_0j10
private theorem n3891_0_0j0 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t0
private theorem n3891_0_0j1 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t1
private theorem n3891_0_0j2 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t2
private theorem n3891_0_0j3 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t3
private theorem n3891_0_0j5 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t5
private theorem n3891_0_0j6 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3891_0_0v (fun _ => activeSpan126) n3891_0_0t6
private theorem n3891_0_0j7 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t7
private theorem n3891_0_0j8 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t8
private theorem n3891_0_0j9 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3891_0_0v (by simp) n3891_0_0t9
private theorem n3891_0_0j4 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3891_valid endpointValue3892_valid endpointPass3891_4
private theorem n3891_0_0j10 : SpanFeatureComponent (atomOwner ⟨3891,by decide⟩) 126 (⟨132632577,209715200,by decide,by decide⟩ : ℚ) (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3891_valid endpointValue3892_valid endpointPass3891_10
theorem atomReplay3891 : Numerics.SpanFeatureBounds (atomOwner ⟨3891,by decide⟩) (atomSpan ⟨3891,by decide⟩) (atomLeft ⟨3891,by decide⟩) (atomRight ⟨3891,by decide⟩) := by
  have hs : atomSpan ⟨3891,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3891,by decide⟩ = (⟨132632577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3891,by decide⟩ = (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3891_0_0j0
  · exact n3891_0_0j1
  · exact n3891_0_0j2
  · exact n3891_0_0j3
  · exact n3891_0_0j4
  · exact n3891_0_0j5
  · exact n3891_0_0j6
  · exact n3891_0_0j7
  · exact n3891_0_0j8
  · exact n3891_0_0j9
  · exact n3891_0_0j10
private theorem n3892_0_0j0 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t0
private theorem n3892_0_0j1 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t1
private theorem n3892_0_0j2 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t2
private theorem n3892_0_0j3 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t3
private theorem n3892_0_0j5 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t5
private theorem n3892_0_0j6 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3892_0_0v (fun _ => activeSpan126) n3892_0_0t6
private theorem n3892_0_0j7 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t7
private theorem n3892_0_0j8 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t8
private theorem n3892_0_0j9 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3892_0_0v (by simp) n3892_0_0t9
private theorem n3892_0_0j4 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3892_valid endpointValue3893_valid endpointPass3892_4
private theorem n3892_0_0j10 : SpanFeatureComponent (atomOwner ⟨3892,by decide⟩) 126 (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) (⟨447648769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3892_valid endpointValue3893_valid endpointPass3892_10
theorem atomReplay3892 : Numerics.SpanFeatureBounds (atomOwner ⟨3892,by decide⟩) (atomSpan ⟨3892,by decide⟩) (atomLeft ⟨3892,by decide⟩) (atomRight ⟨3892,by decide⟩) := by
  have hs : atomSpan ⟨3892,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3892,by decide⟩ = (⟨28649078909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3892,by decide⟩ = (⟨447648769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3892_0_0j0
  · exact n3892_0_0j1
  · exact n3892_0_0j2
  · exact n3892_0_0j3
  · exact n3892_0_0j4
  · exact n3892_0_0j5
  · exact n3892_0_0j6
  · exact n3892_0_0j7
  · exact n3892_0_0j8
  · exact n3892_0_0j9
  · exact n3892_0_0j10
private theorem n3893_0_0j0 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t0
private theorem n3893_0_0j1 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t1
private theorem n3893_0_0j2 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t2
private theorem n3893_0_0j3 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t3
private theorem n3893_0_0j5 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t5
private theorem n3893_0_0j6 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3893_0_0v (fun _ => activeSpan126) n3893_0_0t6
private theorem n3893_0_0j7 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t7
private theorem n3893_0_0j8 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t8
private theorem n3893_0_0j9 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3893_0_0v (by simp) n3893_0_0t9
private theorem n3893_0_0j4 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3893_valid endpointValue3894_valid endpointPass3893_4
private theorem n3893_0_0j10 : SpanFeatureComponent (atomOwner ⟨3893,by decide⟩) 126 (⟨447648769,707788800,by decide,by decide⟩ : ℚ) (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3893_valid endpointValue3894_valid endpointPass3893_10
theorem atomReplay3893 : Numerics.SpanFeatureBounds (atomOwner ⟨3893,by decide⟩) (atomSpan ⟨3893,by decide⟩) (atomLeft ⟨3893,by decide⟩) (atomRight ⟨3893,by decide⟩) := by
  have hs : atomSpan ⟨3893,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3893,by decide⟩ = (⟨447648769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3893,by decide⟩ = (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3893_0_0j0
  · exact n3893_0_0j1
  · exact n3893_0_0j2
  · exact n3893_0_0j3
  · exact n3893_0_0j4
  · exact n3893_0_0j5
  · exact n3893_0_0j6
  · exact n3893_0_0j7
  · exact n3893_0_0j8
  · exact n3893_0_0j9
  · exact n3893_0_0j10
private theorem n3894_0_0j0 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t0
private theorem n3894_0_0j1 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t1
private theorem n3894_0_0j2 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t2
private theorem n3894_0_0j3 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t3
private theorem n3894_0_0j5 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t5
private theorem n3894_0_0j6 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3894_0_0v (fun _ => activeSpan126) n3894_0_0t6
private theorem n3894_0_0j7 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t7
private theorem n3894_0_0j8 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t8
private theorem n3894_0_0j9 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3894_0_0v (by simp) n3894_0_0t9
private theorem n3894_0_0j4 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3894_valid endpointValue3895_valid endpointPass3894_4
private theorem n3894_0_0j10 : SpanFeatureComponent (atomOwner ⟨3894,by decide⟩) 126 (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3894_valid endpointValue3895_valid endpointPass3894_10
theorem atomReplay3894 : Numerics.SpanFeatureBounds (atomOwner ⟨3894,by decide⟩) (atomSpan ⟨3894,by decide⟩) (atomLeft ⟨3894,by decide⟩) (atomRight ⟨3894,by decide⟩) := by
  have hs : atomSpan ⟨3894,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3894,by decide⟩ = (⟨1061109761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3894,by decide⟩ = (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3894_0_0j0
  · exact n3894_0_0j1
  · exact n3894_0_0j2
  · exact n3894_0_0j3
  · exact n3894_0_0j4
  · exact n3894_0_0j5
  · exact n3894_0_0j6
  · exact n3894_0_0j7
  · exact n3894_0_0j8
  · exact n3894_0_0j9
  · exact n3894_0_0j10
private theorem n3895_0_0j0 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t0
private theorem n3895_0_0j1 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t1
private theorem n3895_0_0j2 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t2
private theorem n3895_0_0j3 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t3
private theorem n3895_0_0j5 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t5
private theorem n3895_0_0j6 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3895_0_0v (fun _ => activeSpan126) n3895_0_0t6
private theorem n3895_0_0j7 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t7
private theorem n3895_0_0j8 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t8
private theorem n3895_0_0j9 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3895_0_0v (by simp) n3895_0_0t9
private theorem n3895_0_0j4 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3895_valid endpointValue3896_valid endpointPass3895_4
private theorem n3895_0_0j10 : SpanFeatureComponent (atomOwner ⟨3895,by decide⟩) 126 (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3895_valid endpointValue3896_valid endpointPass3895_10
theorem atomReplay3895 : Numerics.SpanFeatureBounds (atomOwner ⟨3895,by decide⟩) (atomSpan ⟨3895,by decide⟩) (atomLeft ⟨3895,by decide⟩) (atomRight ⟨3895,by decide⟩) := by
  have hs : atomSpan ⟨3895,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3895,by decide⟩ = (⟨3581300737,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3895,by decide⟩ = (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3895_0_0j0
  · exact n3895_0_0j1
  · exact n3895_0_0j2
  · exact n3895_0_0j3
  · exact n3895_0_0j4
  · exact n3895_0_0j5
  · exact n3895_0_0j6
  · exact n3895_0_0j7
  · exact n3895_0_0j8
  · exact n3895_0_0j9
  · exact n3895_0_0j10
private theorem n3896_0_0j0 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t0
private theorem n3896_0_0j1 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t1
private theorem n3896_0_0j2 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t2
private theorem n3896_0_0j3 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t3
private theorem n3896_0_0j5 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t5
private theorem n3896_0_0j6 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3896_0_0v (fun _ => activeSpan126) n3896_0_0t6
private theorem n3896_0_0j7 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t7
private theorem n3896_0_0j8 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t8
private theorem n3896_0_0j9 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3896_0_0v (by simp) n3896_0_0t9
private theorem n3896_0_0j4 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3896_valid endpointValue3897_valid endpointPass3896_4
private theorem n3896_0_0j10 : SpanFeatureComponent (atomOwner ⟨3896,by decide⟩) 126 (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) (⟨253,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3896_valid endpointValue3897_valid endpointPass3896_10
theorem atomReplay3896 : Numerics.SpanFeatureBounds (atomOwner ⟨3896,by decide⟩) (atomSpan ⟨3896,by decide⟩) (atomLeft ⟨3896,by decide⟩) (atomRight ⟨3896,by decide⟩) := by
  have hs : atomSpan ⟨3896,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3896,by decide⟩ = (⟨28650848257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3896,by decide⟩ = (⟨253,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3896_0_0j0
  · exact n3896_0_0j1
  · exact n3896_0_0j2
  · exact n3896_0_0j3
  · exact n3896_0_0j4
  · exact n3896_0_0j5
  · exact n3896_0_0j6
  · exact n3896_0_0j7
  · exact n3896_0_0j8
  · exact n3896_0_0j9
  · exact n3896_0_0j10
private theorem n3897_0_0j0 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t0
private theorem n3897_0_0j1 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t1
private theorem n3897_0_0j2 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t2
private theorem n3897_0_0j3 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t3
private theorem n3897_0_0j5 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t5
private theorem n3897_0_0j6 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3897_0_0v (fun _ => activeSpan126) n3897_0_0t6
private theorem n3897_0_0j7 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t7
private theorem n3897_0_0j8 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t8
private theorem n3897_0_0j9 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3897_0_0v (by simp) n3897_0_0t9
private theorem n3897_0_0j4 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3897_valid endpointValue3898_valid endpointPass3897_4
private theorem n3897_0_0j10 : SpanFeatureComponent (atomOwner ⟨3897,by decide⟩) 126 (⟨253,400,by decide,by decide⟩ : ℚ) (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3897_valid endpointValue3898_valid endpointPass3897_10
theorem atomReplay3897 : Numerics.SpanFeatureBounds (atomOwner ⟨3897,by decide⟩) (atomSpan ⟨3897,by decide⟩) (atomLeft ⟨3897,by decide⟩) (atomRight ⟨3897,by decide⟩) := by
  have hs : atomSpan ⟨3897,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3897,by decide⟩ = (⟨253,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3897,by decide⟩ = (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3897_0_0j0
  · exact n3897_0_0j1
  · exact n3897_0_0j2
  · exact n3897_0_0j3
  · exact n3897_0_0j4
  · exact n3897_0_0j5
  · exact n3897_0_0j6
  · exact n3897_0_0j7
  · exact n3897_0_0j8
  · exact n3897_0_0j9
  · exact n3897_0_0j10
private theorem n3898_0_0j0 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t0
private theorem n3898_0_0j1 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t1
private theorem n3898_0_0j2 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t2
private theorem n3898_0_0j3 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t3
private theorem n3898_0_0j5 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t5
private theorem n3898_0_0j6 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3898_0_0v (fun _ => activeSpan126) n3898_0_0t6
private theorem n3898_0_0j7 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t7
private theorem n3898_0_0j8 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t8
private theorem n3898_0_0j9 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3898_0_0v (by simp) n3898_0_0t9
private theorem n3898_0_0j4 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3898_valid endpointValue3899_valid endpointPass3898_4
private theorem n3898_0_0j10 : SpanFeatureComponent (atomOwner ⟨3898,by decide⟩) 126 (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3898_valid endpointValue3899_valid endpointPass3898_10
theorem atomReplay3898 : Numerics.SpanFeatureBounds (atomOwner ⟨3898,by decide⟩) (atomSpan ⟨3898,by decide⟩) (atomLeft ⟨3898,by decide⟩) (atomRight ⟨3898,by decide⟩) := by
  have hs : atomSpan ⟨3898,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3898,by decide⟩ = (⟨28651732991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3898,by decide⟩ = (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3898_0_0j0
  · exact n3898_0_0j1
  · exact n3898_0_0j2
  · exact n3898_0_0j3
  · exact n3898_0_0j4
  · exact n3898_0_0j5
  · exact n3898_0_0j6
  · exact n3898_0_0j7
  · exact n3898_0_0j8
  · exact n3898_0_0j9
  · exact n3898_0_0j10
private theorem n3899_0_0j0 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t0
private theorem n3899_0_0j1 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t1
private theorem n3899_0_0j2 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t2
private theorem n3899_0_0j3 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t3
private theorem n3899_0_0j5 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t5
private theorem n3899_0_0j6 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3899_0_0v (fun _ => activeSpan126) n3899_0_0t6
private theorem n3899_0_0j7 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t7
private theorem n3899_0_0j8 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t8
private theorem n3899_0_0j9 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3899_0_0v (by simp) n3899_0_0t9
private theorem n3899_0_0j4 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3899_valid endpointValue3900_valid endpointPass3899_4
private theorem n3899_0_0j10 : SpanFeatureComponent (atomOwner ⟨3899,by decide⟩) 126 (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3899_valid endpointValue3900_valid endpointPass3899_10
theorem atomReplay3899 : Numerics.SpanFeatureBounds (atomOwner ⟨3899,by decide⟩) (atomSpan ⟨3899,by decide⟩) (atomLeft ⟨3899,by decide⟩) (atomRight ⟨3899,by decide⟩) := by
  have hs : atomSpan ⟨3899,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3899,by decide⟩ = (⟨3581521919,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3899,by decide⟩ = (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3899_0_0j0
  · exact n3899_0_0j1
  · exact n3899_0_0j2
  · exact n3899_0_0j3
  · exact n3899_0_0j4
  · exact n3899_0_0j5
  · exact n3899_0_0j6
  · exact n3899_0_0j7
  · exact n3899_0_0j8
  · exact n3899_0_0j9
  · exact n3899_0_0j10
private theorem n3900_0_0j0 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t0
private theorem n3900_0_0j1 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t1
private theorem n3900_0_0j2 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t2
private theorem n3900_0_0j3 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t3
private theorem n3900_0_0j5 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t5
private theorem n3900_0_0j6 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3900_0_0v (fun _ => activeSpan126) n3900_0_0t6
private theorem n3900_0_0j7 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t7
private theorem n3900_0_0j8 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t8
private theorem n3900_0_0j9 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3900_0_0v (by simp) n3900_0_0t9
private theorem n3900_0_0j4 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3900_valid endpointValue3901_valid endpointPass3900_4
private theorem n3900_0_0j10 : SpanFeatureComponent (atomOwner ⟨3900,by decide⟩) 126 (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) (⟨447704063,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3900_valid endpointValue3901_valid endpointPass3900_10
theorem atomReplay3900 : Numerics.SpanFeatureBounds (atomOwner ⟨3900,by decide⟩) (atomSpan ⟨3900,by decide⟩) (atomLeft ⟨3900,by decide⟩) (atomRight ⟨3900,by decide⟩) := by
  have hs : atomSpan ⟨3900,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3900,by decide⟩ = (⟨1061208063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3900,by decide⟩ = (⟨447704063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3900_0_0j0
  · exact n3900_0_0j1
  · exact n3900_0_0j2
  · exact n3900_0_0j3
  · exact n3900_0_0j4
  · exact n3900_0_0j5
  · exact n3900_0_0j6
  · exact n3900_0_0j7
  · exact n3900_0_0j8
  · exact n3900_0_0j9
  · exact n3900_0_0j10
private theorem n3901_0_0j0 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t0
private theorem n3901_0_0j1 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t1
private theorem n3901_0_0j2 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t2
private theorem n3901_0_0j3 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t3
private theorem n3901_0_0j5 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t5
private theorem n3901_0_0j6 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3901_0_0v (fun _ => activeSpan126) n3901_0_0t6
private theorem n3901_0_0j7 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t7
private theorem n3901_0_0j8 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t8
private theorem n3901_0_0j9 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3901_0_0v (by simp) n3901_0_0t9
private theorem n3901_0_0j4 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3901_valid endpointValue3902_valid endpointPass3901_4
private theorem n3901_0_0j10 : SpanFeatureComponent (atomOwner ⟨3901,by decide⟩) 126 (⟨447704063,707788800,by decide,by decide⟩ : ℚ) (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3901_valid endpointValue3902_valid endpointPass3901_10
theorem atomReplay3901 : Numerics.SpanFeatureBounds (atomOwner ⟨3901,by decide⟩) (atomSpan ⟨3901,by decide⟩) (atomLeft ⟨3901,by decide⟩) (atomRight ⟨3901,by decide⟩) := by
  have hs : atomSpan ⟨3901,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3901,by decide⟩ = (⟨447704063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3901,by decide⟩ = (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3901_0_0j0
  · exact n3901_0_0j1
  · exact n3901_0_0j2
  · exact n3901_0_0j3
  · exact n3901_0_0j4
  · exact n3901_0_0j5
  · exact n3901_0_0j6
  · exact n3901_0_0j7
  · exact n3901_0_0j8
  · exact n3901_0_0j9
  · exact n3901_0_0j10
private theorem n3902_0_0j0 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t0
private theorem n3902_0_0j1 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t1
private theorem n3902_0_0j2 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t2
private theorem n3902_0_0j3 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t3
private theorem n3902_0_0j5 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t5
private theorem n3902_0_0j6 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3902_0_0v (fun _ => activeSpan126) n3902_0_0t6
private theorem n3902_0_0j7 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t7
private theorem n3902_0_0j8 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t8
private theorem n3902_0_0j9 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3902_0_0v (by simp) n3902_0_0t9
private theorem n3902_0_0j4 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3902_valid endpointValue3903_valid endpointPass3902_4
private theorem n3902_0_0j10 : SpanFeatureComponent (atomOwner ⟨3902,by decide⟩) 126 (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) (⟨132657151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3902_valid endpointValue3903_valid endpointPass3902_10
theorem atomReplay3902 : Numerics.SpanFeatureBounds (atomOwner ⟨3902,by decide⟩) (atomSpan ⟨3902,by decide⟩) (atomLeft ⟨3902,by decide⟩) (atomRight ⟨3902,by decide⟩) := by
  have hs : atomSpan ⟨3902,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3902,by decide⟩ = (⟨28653502339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3902,by decide⟩ = (⟨132657151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3902_0_0j0
  · exact n3902_0_0j1
  · exact n3902_0_0j2
  · exact n3902_0_0j3
  · exact n3902_0_0j4
  · exact n3902_0_0j5
  · exact n3902_0_0j6
  · exact n3902_0_0j7
  · exact n3902_0_0j8
  · exact n3902_0_0j9
  · exact n3902_0_0j10
private theorem n3903_0_0j0 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t0
private theorem n3903_0_0j1 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t1
private theorem n3903_0_0j2 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t2
private theorem n3903_0_0j3 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t3
private theorem n3903_0_0j5 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t5
private theorem n3903_0_0j6 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3903_0_0v (fun _ => activeSpan126) n3903_0_0t6
private theorem n3903_0_0j7 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t7
private theorem n3903_0_0j8 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t8
private theorem n3903_0_0j9 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3903_0_0v (by simp) n3903_0_0t9
private theorem n3903_0_0j4 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3903_valid endpointValue3904_valid endpointPass3903_4
private theorem n3903_0_0j10 : SpanFeatureComponent (atomOwner ⟨3903,by decide⟩) 126 (⟨132657151,209715200,by decide,by decide⟩ : ℚ) (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3903_valid endpointValue3904_valid endpointPass3903_10
theorem atomReplay3903 : Numerics.SpanFeatureBounds (atomOwner ⟨3903,by decide⟩) (atomSpan ⟨3903,by decide⟩) (atomLeft ⟨3903,by decide⟩) (atomRight ⟨3903,by decide⟩) := by
  have hs : atomSpan ⟨3903,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3903,by decide⟩ = (⟨132657151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3903,by decide⟩ = (⟨28654386857,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3903_0_0j0
  · exact n3903_0_0j1
  · exact n3903_0_0j2
  · exact n3903_0_0j3
  · exact n3903_0_0j4
  · exact n3903_0_0j5
  · exact n3903_0_0j6
  · exact n3903_0_0j7
  · exact n3903_0_0j8
  · exact n3903_0_0j9
  · exact n3903_0_0j10

theorem replayPart121 : CoversIndices AtomReplayed 3872 3904 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3872 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3872
  · intro h
    exact atomReplay3873
  · intro h
    exact atomReplay3874
  · intro h
    exact atomReplay3875
  · intro h
    exact atomReplay3876
  · intro h
    exact atomReplay3877
  · intro h
    exact atomReplay3878
  · intro h
    exact atomReplay3879
  · intro h
    exact atomReplay3880
  · intro h
    exact atomReplay3881
  · intro h
    exact atomReplay3882
  · intro h
    exact atomReplay3883
  · intro h
    exact atomReplay3884
  · intro h
    exact atomReplay3885
  · intro h
    exact atomReplay3886
  · intro h
    exact atomReplay3887
  · intro h
    exact atomReplay3888
  · intro h
    exact atomReplay3889
  · intro h
    exact atomReplay3890
  · intro h
    exact atomReplay3891
  · intro h
    exact atomReplay3892
  · intro h
    exact atomReplay3893
  · intro h
    exact atomReplay3894
  · intro h
    exact atomReplay3895
  · intro h
    exact atomReplay3896
  · intro h
    exact atomReplay3897
  · intro h
    exact atomReplay3898
  · intro h
    exact atomReplay3899
  · intro h
    exact atomReplay3900
  · intro h
    exact atomReplay3901
  · intro h
    exact atomReplay3902
  · intro h
    exact atomReplay3903
end Frankl.CertificateFeature
