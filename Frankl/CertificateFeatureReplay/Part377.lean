import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part377
import Frankl.CertificateFeatureReplay.Part375
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12064_0_0j0 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t0
private theorem n12064_0_0j1 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t1
private theorem n12064_0_0j2 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t2
private theorem n12064_0_0j3 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t3
private theorem n12064_0_0j5 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t5
private theorem n12064_0_0j6 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12064_0_0v (fun _ => activeSpan140) n12064_0_0t6
private theorem n12064_0_0j7 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t7
private theorem n12064_0_0j8 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t8
private theorem n12064_0_0j9 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12064_0_0v (by simp) n12064_0_0t9
private theorem n12064_0_0j4 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12064_valid endpointValue12065_valid endpointPass12064_4
private theorem n12064_0_0j10 : SpanFeatureComponent (atomOwner ⟨12064,by decide⟩) 140 (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12064_valid endpointValue12065_valid endpointPass12064_10
theorem atomReplay12064 : Numerics.SpanFeatureBounds (atomOwner ⟨12064,by decide⟩) (atomSpan ⟨12064,by decide⟩) (atomLeft ⟨12064,by decide⟩) (atomRight ⟨12064,by decide⟩) := by
  have hs : atomSpan ⟨12064,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12064,by decide⟩ = (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12064,by decide⟩ = (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12064_0_0j0
  · exact n12064_0_0j1
  · exact n12064_0_0j2
  · exact n12064_0_0j3
  · exact n12064_0_0j4
  · exact n12064_0_0j5
  · exact n12064_0_0j6
  · exact n12064_0_0j7
  · exact n12064_0_0j8
  · exact n12064_0_0j9
  · exact n12064_0_0j10
private theorem n12065_0_0j0 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t0
private theorem n12065_0_0j1 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t1
private theorem n12065_0_0j2 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t2
private theorem n12065_0_0j3 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t3
private theorem n12065_0_0j5 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t5
private theorem n12065_0_0j6 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12065_0_0v (fun _ => activeSpan140) n12065_0_0t6
private theorem n12065_0_0j7 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t7
private theorem n12065_0_0j8 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t8
private theorem n12065_0_0j9 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12065_0_0v (by simp) n12065_0_0t9
private theorem n12065_0_0j4 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12065_valid endpointValue12066_valid endpointPass12065_4
private theorem n12065_0_0j10 : SpanFeatureComponent (atomOwner ⟨12065,by decide⟩) 140 (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) (⟨7203,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12065_valid endpointValue12066_valid endpointPass12065_10
theorem atomReplay12065 : Numerics.SpanFeatureBounds (atomOwner ⟨12065,by decide⟩) (atomSpan ⟨12065,by decide⟩) (atomLeft ⟨12065,by decide⟩) (atomRight ⟨12065,by decide⟩) := by
  have hs : atomSpan ⟨12065,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12065,by decide⟩ = (⟨31863352033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12065,by decide⟩ = (⟨7203,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12065_0_0j0
  · exact n12065_0_0j1
  · exact n12065_0_0j2
  · exact n12065_0_0j3
  · exact n12065_0_0j4
  · exact n12065_0_0j5
  · exact n12065_0_0j6
  · exact n12065_0_0j7
  · exact n12065_0_0j8
  · exact n12065_0_0j9
  · exact n12065_0_0j10
private theorem n12066_0_0j0 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t0
private theorem n12066_0_0j1 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t1
private theorem n12066_0_0j2 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t2
private theorem n12066_0_0j3 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t3
private theorem n12066_0_0j5 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t5
private theorem n12066_0_0j6 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12066_0_0v (fun _ => activeSpan140) n12066_0_0t6
private theorem n12066_0_0j7 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t7
private theorem n12066_0_0j8 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t8
private theorem n12066_0_0j9 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12066_0_0v (by simp) n12066_0_0t9
private theorem n12066_0_0j4 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12066_valid endpointValue12067_valid endpointPass12066_4
private theorem n12066_0_0j10 : SpanFeatureComponent (atomOwner ⟨12066,by decide⟩) 140 (⟨7203,10240,by decide,by decide⟩ : ℚ) (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12066_valid endpointValue12067_valid endpointPass12066_10
theorem atomReplay12066 : Numerics.SpanFeatureBounds (atomOwner ⟨12066,by decide⟩) (atomSpan ⟨12066,by decide⟩) (atomLeft ⟨12066,by decide⟩) (atomRight ⟨12066,by decide⟩) := by
  have hs : atomSpan ⟨12066,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12066,by decide⟩ = (⟨7203,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12066,by decide⟩ = (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12066_0_0j0
  · exact n12066_0_0j1
  · exact n12066_0_0j2
  · exact n12066_0_0j3
  · exact n12066_0_0j4
  · exact n12066_0_0j5
  · exact n12066_0_0j6
  · exact n12066_0_0j7
  · exact n12066_0_0j8
  · exact n12066_0_0j9
  · exact n12066_0_0j10
private theorem n12067_0_0j0 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t0
private theorem n12067_0_0j1 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t1
private theorem n12067_0_0j2 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t2
private theorem n12067_0_0j3 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t3
private theorem n12067_0_0j5 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t5
private theorem n12067_0_0j6 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12067_0_0v (fun _ => activeSpan140) n12067_0_0t6
private theorem n12067_0_0j7 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t7
private theorem n12067_0_0j8 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t8
private theorem n12067_0_0j9 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12067_0_0v (by simp) n12067_0_0t9
private theorem n12067_0_0j4 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12067_valid endpointValue12068_valid endpointPass12067_4
private theorem n12067_0_0j10 : SpanFeatureComponent (atomOwner ⟨12067,by decide⟩) 140 (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12067_valid endpointValue12068_valid endpointPass12067_10
theorem atomReplay12067 : Numerics.SpanFeatureBounds (atomOwner ⟨12067,by decide⟩) (atomSpan ⟨12067,by decide⟩) (atomLeft ⟨12067,by decide⟩) (atomRight ⟨12067,by decide⟩) := by
  have hs : atomSpan ⟨12067,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12067,by decide⟩ = (⟨31864181471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12067,by decide⟩ = (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12067_0_0j0
  · exact n12067_0_0j1
  · exact n12067_0_0j2
  · exact n12067_0_0j3
  · exact n12067_0_0j4
  · exact n12067_0_0j5
  · exact n12067_0_0j6
  · exact n12067_0_0j7
  · exact n12067_0_0j8
  · exact n12067_0_0j9
  · exact n12067_0_0j10
private theorem n12068_0_0j0 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t0
private theorem n12068_0_0j1 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t1
private theorem n12068_0_0j2 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t2
private theorem n12068_0_0j3 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t3
private theorem n12068_0_0j5 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t5
private theorem n12068_0_0j6 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12068_0_0v (fun _ => activeSpan140) n12068_0_0t6
private theorem n12068_0_0j7 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t7
private theorem n12068_0_0j8 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t8
private theorem n12068_0_0j9 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12068_0_0v (by simp) n12068_0_0t9
private theorem n12068_0_0j4 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12068_valid endpointValue12069_valid endpointPass12068_4
private theorem n12068_0_0j10 : SpanFeatureComponent (atomOwner ⟨12068,by decide⟩) 140 (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12068_valid endpointValue12069_valid endpointPass12068_10
theorem atomReplay12068 : Numerics.SpanFeatureBounds (atomOwner ⟨12068,by decide⟩) (atomSpan ⟨12068,by decide⟩) (atomLeft ⟨12068,by decide⟩) (atomRight ⟨12068,by decide⟩) := by
  have hs : atomSpan ⟨12068,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12068,by decide⟩ = (⟨796614883,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12068,by decide⟩ = (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12068_0_0j0
  · exact n12068_0_0j1
  · exact n12068_0_0j2
  · exact n12068_0_0j3
  · exact n12068_0_0j4
  · exact n12068_0_0j5
  · exact n12068_0_0j6
  · exact n12068_0_0j7
  · exact n12068_0_0j8
  · exact n12068_0_0j9
  · exact n12068_0_0j10
private theorem n12069_0_0j0 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t0
private theorem n12069_0_0j1 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t1
private theorem n12069_0_0j2 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t2
private theorem n12069_0_0j3 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t3
private theorem n12069_0_0j5 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t5
private theorem n12069_0_0j6 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12069_0_0v (fun _ => activeSpan140) n12069_0_0t6
private theorem n12069_0_0j7 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t7
private theorem n12069_0_0j8 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t8
private theorem n12069_0_0j9 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12069_0_0v (by simp) n12069_0_0t9
private theorem n12069_0_0j4 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12069_valid endpointValue12070_valid endpointPass12069_4
private theorem n12069_0_0j10 : SpanFeatureComponent (atomOwner ⟨12069,by decide⟩) 140 (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) (⟨497897207,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12069_valid endpointValue12070_valid endpointPass12069_10
theorem atomReplay12069 : Numerics.SpanFeatureBounds (atomOwner ⟨12069,by decide⟩) (atomSpan ⟨12069,by decide⟩) (atomLeft ⟨12069,by decide⟩) (atomRight ⟨12069,by decide⟩) := by
  have hs : atomSpan ⟨12069,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12069,by decide⟩ = (⟨1180185503,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12069,by decide⟩ = (⟨497897207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12069_0_0j0
  · exact n12069_0_0j1
  · exact n12069_0_0j2
  · exact n12069_0_0j3
  · exact n12069_0_0j4
  · exact n12069_0_0j5
  · exact n12069_0_0j6
  · exact n12069_0_0j7
  · exact n12069_0_0j8
  · exact n12069_0_0j9
  · exact n12069_0_0j10
private theorem n12070_0_0j0 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t0
private theorem n12070_0_0j1 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t1
private theorem n12070_0_0j2 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t2
private theorem n12070_0_0j3 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t3
private theorem n12070_0_0j5 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t5
private theorem n12070_0_0j6 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12070_0_0v (fun _ => activeSpan140) n12070_0_0t6
private theorem n12070_0_0j7 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t7
private theorem n12070_0_0j8 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t8
private theorem n12070_0_0j9 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12070_0_0v (by simp) n12070_0_0t9
private theorem n12070_0_0j4 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12070_valid endpointValue12071_valid endpointPass12070_4
private theorem n12070_0_0j10 : SpanFeatureComponent (atomOwner ⟨12070,by decide⟩) 140 (⟨497897207,707788800,by decide,by decide⟩ : ℚ) (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12070_valid endpointValue12071_valid endpointPass12070_10
theorem atomReplay12070 : Numerics.SpanFeatureBounds (atomOwner ⟨12070,by decide⟩) (atomSpan ⟨12070,by decide⟩) (atomLeft ⟨12070,by decide⟩) (atomRight ⟨12070,by decide⟩) := by
  have hs : atomSpan ⟨12070,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12070,by decide⟩ = (⟨497897207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12070,by decide⟩ = (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12070_0_0j0
  · exact n12070_0_0j1
  · exact n12070_0_0j2
  · exact n12070_0_0j3
  · exact n12070_0_0j4
  · exact n12070_0_0j5
  · exact n12070_0_0j6
  · exact n12070_0_0j7
  · exact n12070_0_0j8
  · exact n12070_0_0j9
  · exact n12070_0_0j10
private theorem n12071_0_0j0 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t0
private theorem n12071_0_0j1 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t1
private theorem n12071_0_0j2 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t2
private theorem n12071_0_0j3 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t3
private theorem n12071_0_0j5 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t5
private theorem n12071_0_0j6 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12071_0_0v (fun _ => activeSpan140) n12071_0_0t6
private theorem n12071_0_0j7 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t7
private theorem n12071_0_0j8 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t8
private theorem n12071_0_0j9 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12071_0_0v (by simp) n12071_0_0t9
private theorem n12071_0_0j4 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12071_valid endpointValue12072_valid endpointPass12071_4
private theorem n12071_0_0j10 : SpanFeatureComponent (atomOwner ⟨12071,by decide⟩) 140 (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) (⟨147528911,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12071_valid endpointValue12072_valid endpointPass12071_10
theorem atomReplay12071 : Numerics.SpanFeatureBounds (atomOwner ⟨12071,by decide⟩) (atomSpan ⟨12071,by decide⟩) (atomLeft ⟨12071,by decide⟩) (atomRight ⟨12071,by decide⟩) := by
  have hs : atomSpan ⟨12071,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12071,by decide⟩ = (⟨6373166663,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12071,by decide⟩ = (⟨147528911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12071_0_0j0
  · exact n12071_0_0j1
  · exact n12071_0_0j2
  · exact n12071_0_0j3
  · exact n12071_0_0j4
  · exact n12071_0_0j5
  · exact n12071_0_0j6
  · exact n12071_0_0j7
  · exact n12071_0_0j8
  · exact n12071_0_0j9
  · exact n12071_0_0j10
private theorem n12072_0_0j0 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t0
private theorem n12072_0_0j1 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t1
private theorem n12072_0_0j2 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t2
private theorem n12072_0_0j3 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t3
private theorem n12072_0_0j5 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t5
private theorem n12072_0_0j6 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12072_0_0v (fun _ => activeSpan140) n12072_0_0t6
private theorem n12072_0_0j7 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t7
private theorem n12072_0_0j8 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t8
private theorem n12072_0_0j9 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12072_0_0v (by simp) n12072_0_0t9
private theorem n12072_0_0j4 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12072_valid endpointValue12073_valid endpointPass12072_4
private theorem n12072_0_0j10 : SpanFeatureComponent (atomOwner ⟨12072,by decide⟩) 140 (⟨147528911,209715200,by decide,by decide⟩ : ℚ) (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12072_valid endpointValue12073_valid endpointPass12072_10
theorem atomReplay12072 : Numerics.SpanFeatureBounds (atomOwner ⟨12072,by decide⟩) (atomSpan ⟨12072,by decide⟩) (atomLeft ⟨12072,by decide⟩) (atomRight ⟨12072,by decide⟩) := by
  have hs : atomSpan ⟨12072,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12072,by decide⟩ = (⟨147528911,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12072,by decide⟩ = (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12072_0_0j0
  · exact n12072_0_0j1
  · exact n12072_0_0j2
  · exact n12072_0_0j3
  · exact n12072_0_0j4
  · exact n12072_0_0j5
  · exact n12072_0_0j6
  · exact n12072_0_0j7
  · exact n12072_0_0j8
  · exact n12072_0_0j9
  · exact n12072_0_0j10
private theorem n12073_0_0j0 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t0
private theorem n12073_0_0j1 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t1
private theorem n12073_0_0j2 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t2
private theorem n12073_0_0j3 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t3
private theorem n12073_0_0j5 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t5
private theorem n12073_0_0j6 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12073_0_0v (fun _ => activeSpan140) n12073_0_0t6
private theorem n12073_0_0j7 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t7
private theorem n12073_0_0j8 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t8
private theorem n12073_0_0j9 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12073_0_0v (by simp) n12073_0_0t9
private theorem n12073_0_0j4 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12073_valid endpointValue12074_valid endpointPass12073_4
private theorem n12073_0_0j10 : SpanFeatureComponent (atomOwner ⟨12073,by decide⟩) 140 (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) (⟨62240363,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12073_valid endpointValue12074_valid endpointPass12073_10
theorem atomReplay12073 : Numerics.SpanFeatureBounds (atomOwner ⟨12073,by decide⟩) (atomSpan ⟨12073,by decide⟩) (atomLeft ⟨12073,by decide⟩) (atomRight ⟨12073,by decide⟩) := by
  have hs : atomSpan ⟨12073,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12073,by decide⟩ = (⟨1274666225,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12073,by decide⟩ = (⟨62240363,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12073_0_0j0
  · exact n12073_0_0j1
  · exact n12073_0_0j2
  · exact n12073_0_0j3
  · exact n12073_0_0j4
  · exact n12073_0_0j5
  · exact n12073_0_0j6
  · exact n12073_0_0j7
  · exact n12073_0_0j8
  · exact n12073_0_0j9
  · exact n12073_0_0j10
private theorem n12074_0_0j0 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t0
private theorem n12074_0_0j1 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t1
private theorem n12074_0_0j2 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t2
private theorem n12074_0_0j3 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t3
private theorem n12074_0_0j5 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t5
private theorem n12074_0_0j6 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12074_0_0v (fun _ => activeSpan140) n12074_0_0t6
private theorem n12074_0_0j7 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t7
private theorem n12074_0_0j8 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t8
private theorem n12074_0_0j9 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12074_0_0v (by simp) n12074_0_0t9
private theorem n12074_0_0j4 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12074_valid endpointValue12075_valid endpointPass12074_4
private theorem n12074_0_0j10 : SpanFeatureComponent (atomOwner ⟨12074,by decide⟩) 140 (⟨62240363,88473600,by decide,by decide⟩ : ℚ) (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12074_valid endpointValue12075_valid endpointPass12074_10
theorem atomReplay12074 : Numerics.SpanFeatureBounds (atomOwner ⟨12074,by decide⟩) (atomSpan ⟨12074,by decide⟩) (atomLeft ⟨12074,by decide⟩) (atomRight ⟨12074,by decide⟩) := by
  have hs : atomSpan ⟨12074,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12074,by decide⟩ = (⟨62240363,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12074,by decide⟩ = (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12074_0_0j0
  · exact n12074_0_0j1
  · exact n12074_0_0j2
  · exact n12074_0_0j3
  · exact n12074_0_0j4
  · exact n12074_0_0j5
  · exact n12074_0_0j6
  · exact n12074_0_0j7
  · exact n12074_0_0j8
  · exact n12074_0_0j9
  · exact n12074_0_0j10
private theorem n12075_0_0j0 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t0
private theorem n12075_0_0j1 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t1
private theorem n12075_0_0j2 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t2
private theorem n12075_0_0j3 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t3
private theorem n12075_0_0j5 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t5
private theorem n12075_0_0j6 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12075_0_0v (fun _ => activeSpan140) n12075_0_0t6
private theorem n12075_0_0j7 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t7
private theorem n12075_0_0j8 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t8
private theorem n12075_0_0j9 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12075_0_0v (by simp) n12075_0_0t9
private theorem n12075_0_0j4 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12075_valid endpointValue12076_valid endpointPass12075_4
private theorem n12075_0_0j10 : SpanFeatureComponent (atomOwner ⟨12075,by decide⟩) 140 (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12075_valid endpointValue12076_valid endpointPass12075_10
theorem atomReplay12075 : Numerics.SpanFeatureBounds (atomOwner ⟨12075,by decide⟩) (atomSpan ⟨12075,by decide⟩) (atomLeft ⟨12075,by decide⟩) (atomRight ⟨12075,by decide⟩) := by
  have hs : atomSpan ⟨12075,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12075,by decide⟩ = (⟨1180276869,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12075,by decide⟩ = (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12075_0_0j0
  · exact n12075_0_0j1
  · exact n12075_0_0j2
  · exact n12075_0_0j3
  · exact n12075_0_0j4
  · exact n12075_0_0j5
  · exact n12075_0_0j6
  · exact n12075_0_0j7
  · exact n12075_0_0j8
  · exact n12075_0_0j9
  · exact n12075_0_0j10
private theorem n12076_0_0j0 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t0
private theorem n12076_0_0j1 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t1
private theorem n12076_0_0j2 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t2
private theorem n12076_0_0j3 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t3
private theorem n12076_0_0j5 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t5
private theorem n12076_0_0j6 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12076_0_0v (fun _ => activeSpan140) n12076_0_0t6
private theorem n12076_0_0j7 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t7
private theorem n12076_0_0j8 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t8
private theorem n12076_0_0j9 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12076_0_0v (by simp) n12076_0_0t9
private theorem n12076_0_0j4 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12076_valid endpointValue12077_valid endpointPass12076_4
private theorem n12076_0_0j10 : SpanFeatureComponent (atomOwner ⟨12076,by decide⟩) 140 (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12076_valid endpointValue12077_valid endpointPass12076_10
theorem atomReplay12076 : Numerics.SpanFeatureBounds (atomOwner ⟨12076,by decide⟩) (atomSpan ⟨12076,by decide⟩) (atomLeft ⟨12076,by decide⟩) (atomRight ⟨12076,by decide⟩) := by
  have hs : atomSpan ⟨12076,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12076,by decide⟩ = (⟨796697111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12076,by decide⟩ = (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12076_0_0j0
  · exact n12076_0_0j1
  · exact n12076_0_0j2
  · exact n12076_0_0j3
  · exact n12076_0_0j4
  · exact n12076_0_0j5
  · exact n12076_0_0j6
  · exact n12076_0_0j7
  · exact n12076_0_0j8
  · exact n12076_0_0j9
  · exact n12076_0_0j10
private theorem n12077_0_0j0 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t0
private theorem n12077_0_0j1 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t1
private theorem n12077_0_0j2 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t2
private theorem n12077_0_0j3 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t3
private theorem n12077_0_0j5 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t5
private theorem n12077_0_0j6 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12077_0_0v (fun _ => activeSpan140) n12077_0_0t6
private theorem n12077_0_0j7 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t7
private theorem n12077_0_0j8 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t8
private theorem n12077_0_0j9 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12077_0_0v (by simp) n12077_0_0t9
private theorem n12077_0_0j4 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12077_valid endpointValue12078_valid endpointPass12077_4
private theorem n12077_0_0j10 : SpanFeatureComponent (atomOwner ⟨12077,by decide⟩) 140 (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) (⟨3688507,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12077_valid endpointValue12078_valid endpointPass12077_10
theorem atomReplay12077 : Numerics.SpanFeatureBounds (atomOwner ⟨12077,by decide⟩) (atomSpan ⟨12077,by decide⟩) (atomLeft ⟨12077,by decide⟩) (atomRight ⟨12077,by decide⟩) := by
  have hs : atomSpan ⟨12077,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12077,by decide⟩ = (⟨31868292781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12077,by decide⟩ = (⟨3688507,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12077_0_0j0
  · exact n12077_0_0j1
  · exact n12077_0_0j2
  · exact n12077_0_0j3
  · exact n12077_0_0j4
  · exact n12077_0_0j5
  · exact n12077_0_0j6
  · exact n12077_0_0j7
  · exact n12077_0_0j8
  · exact n12077_0_0j9
  · exact n12077_0_0j10
private theorem n12078_0_0j0 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t0
private theorem n12078_0_0j1 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t1
private theorem n12078_0_0j2 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t2
private theorem n12078_0_0j3 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t3
private theorem n12078_0_0j5 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t5
private theorem n12078_0_0j6 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12078_0_0v (fun _ => activeSpan140) n12078_0_0t6
private theorem n12078_0_0j7 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t7
private theorem n12078_0_0j8 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t8
private theorem n12078_0_0j9 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12078_0_0v (by simp) n12078_0_0t9
private theorem n12078_0_0j4 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12078_valid endpointValue12079_valid endpointPass12078_4
private theorem n12078_0_0j10 : SpanFeatureComponent (atomOwner ⟨12078,by decide⟩) 140 (⟨3688507,5242880,by decide,by decide⟩ : ℚ) (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12078_valid endpointValue12079_valid endpointPass12078_10
theorem atomReplay12078 : Numerics.SpanFeatureBounds (atomOwner ⟨12078,by decide⟩) (atomSpan ⟨12078,by decide⟩) (atomLeft ⟨12078,by decide⟩) (atomRight ⟨12078,by decide⟩) := by
  have hs : atomSpan ⟨12078,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12078,by decide⟩ = (⟨3688507,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12078,by decide⟩ = (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12078_0_0j0
  · exact n12078_0_0j1
  · exact n12078_0_0j2
  · exact n12078_0_0j3
  · exact n12078_0_0j4
  · exact n12078_0_0j5
  · exact n12078_0_0j6
  · exact n12078_0_0j7
  · exact n12078_0_0j8
  · exact n12078_0_0j9
  · exact n12078_0_0j10
private theorem n12079_0_0j0 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t0
private theorem n12079_0_0j1 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t1
private theorem n12079_0_0j2 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t2
private theorem n12079_0_0j3 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t3
private theorem n12079_0_0j5 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t5
private theorem n12079_0_0j6 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12079_0_0v (fun _ => activeSpan140) n12079_0_0t6
private theorem n12079_0_0j7 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t7
private theorem n12079_0_0j8 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t8
private theorem n12079_0_0j9 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12079_0_0v (by simp) n12079_0_0t9
private theorem n12079_0_0j4 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12079_valid endpointValue12080_valid endpointPass12079_4
private theorem n12079_0_0j10 : SpanFeatureComponent (atomOwner ⟨12079,by decide⟩) 140 (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12079_valid endpointValue12080_valid endpointPass12079_10
theorem atomReplay12079 : Numerics.SpanFeatureBounds (atomOwner ⟨12079,by decide⟩) (atomSpan ⟨12079,by decide⟩) (atomLeft ⟨12079,by decide⟩) (atomRight ⟨12079,by decide⟩) := by
  have hs : atomSpan ⟨12079,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12079,by decide⟩ = (⟨31869107531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12079,by decide⟩ = (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12079_0_0j0
  · exact n12079_0_0j1
  · exact n12079_0_0j2
  · exact n12079_0_0j3
  · exact n12079_0_0j4
  · exact n12079_0_0j5
  · exact n12079_0_0j6
  · exact n12079_0_0j7
  · exact n12079_0_0j8
  · exact n12079_0_0j9
  · exact n12079_0_0j10
private theorem n12080_0_0j0 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t0
private theorem n12080_0_0j1 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t1
private theorem n12080_0_0j2 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t2
private theorem n12080_0_0j3 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t3
private theorem n12080_0_0j5 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t5
private theorem n12080_0_0j6 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12080_0_0v (fun _ => activeSpan140) n12080_0_0t6
private theorem n12080_0_0j7 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t7
private theorem n12080_0_0j8 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t8
private theorem n12080_0_0j9 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12080_0_0v (by simp) n12080_0_0t9
private theorem n12080_0_0j4 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12080_valid endpointValue12081_valid endpointPass12080_4
private theorem n12080_0_0j10 : SpanFeatureComponent (atomOwner ⟨12080,by decide⟩) 140 (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) (⟨236073479,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12080_valid endpointValue12081_valid endpointPass12080_10
theorem atomReplay12080 : Numerics.SpanFeatureBounds (atomOwner ⟨12080,by decide⟩) (atomSpan ⟨12080,by decide⟩) (atomLeft ⟨12080,by decide⟩) (atomRight ⟨12080,by decide⟩) := by
  have hs : atomSpan ⟨12080,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12080,by decide⟩ = (⟨3983689241,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12080,by decide⟩ = (⟨236073479,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12080_0_0j0
  · exact n12080_0_0j1
  · exact n12080_0_0j2
  · exact n12080_0_0j3
  · exact n12080_0_0j4
  · exact n12080_0_0j5
  · exact n12080_0_0j6
  · exact n12080_0_0j7
  · exact n12080_0_0j8
  · exact n12080_0_0j9
  · exact n12080_0_0j10
private theorem n12081_0_0j0 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t0
private theorem n12081_0_0j1 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t1
private theorem n12081_0_0j2 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t2
private theorem n12081_0_0j3 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t3
private theorem n12081_0_0j5 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t5
private theorem n12081_0_0j6 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12081_0_0v (fun _ => activeSpan140) n12081_0_0t6
private theorem n12081_0_0j7 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t7
private theorem n12081_0_0j8 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t8
private theorem n12081_0_0j9 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12081_0_0v (by simp) n12081_0_0t9
private theorem n12081_0_0j4 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12081_valid endpointValue12082_valid endpointPass12081_4
private theorem n12081_0_0j10 : SpanFeatureComponent (atomOwner ⟨12081,by decide⟩) 140 (⟨236073479,335544320,by decide,by decide⟩ : ℚ) (⟨7780841,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12081_valid endpointValue12082_valid endpointPass12081_10
theorem atomReplay12081 : Numerics.SpanFeatureBounds (atomOwner ⟨12081,by decide⟩) (atomSpan ⟨12081,by decide⟩) (atomLeft ⟨12081,by decide⟩) (atomRight ⟨12081,by decide⟩) := by
  have hs : atomSpan ⟨12081,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12081,by decide⟩ = (⟨236073479,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12081,by decide⟩ = (⟨7780841,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12081_0_0j0
  · exact n12081_0_0j1
  · exact n12081_0_0j2
  · exact n12081_0_0j3
  · exact n12081_0_0j4
  · exact n12081_0_0j5
  · exact n12081_0_0j6
  · exact n12081_0_0j7
  · exact n12081_0_0j8
  · exact n12081_0_0j9
  · exact n12081_0_0j10
private theorem n12082_0_0j0 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t0
private theorem n12082_0_0j1 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t1
private theorem n12082_0_0j2 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t2
private theorem n12082_0_0j3 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t3
private theorem n12082_0_0j5 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t5
private theorem n12082_0_0j6 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12082_0_0v (fun _ => activeSpan140) n12082_0_0t6
private theorem n12082_0_0j7 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t7
private theorem n12082_0_0j8 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t8
private theorem n12082_0_0j9 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12082_0_0v (by simp) n12082_0_0t9
private theorem n12082_0_0j4 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12082_valid endpointValue12083_valid endpointPass12082_4
private theorem n12082_0_0j10 : SpanFeatureComponent (atomOwner ⟨12082,by decide⟩) 140 (⟨7780841,11059200,by decide,by decide⟩ : ℚ) (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12082_valid endpointValue12083_valid endpointPass12082_10
theorem atomReplay12082 : Numerics.SpanFeatureBounds (atomOwner ⟨12082,by decide⟩) (atomSpan ⟨12082,by decide⟩) (atomLeft ⟨12082,by decide⟩) (atomRight ⟨12082,by decide⟩) := by
  have hs : atomSpan ⟨12082,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12082,by decide⟩ = (⟨7780841,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12082,by decide⟩ = (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12082_0_0j0
  · exact n12082_0_0j1
  · exact n12082_0_0j2
  · exact n12082_0_0j3
  · exact n12082_0_0j4
  · exact n12082_0_0j5
  · exact n12082_0_0j6
  · exact n12082_0_0j7
  · exact n12082_0_0j8
  · exact n12082_0_0j9
  · exact n12082_0_0j10
private theorem n12083_0_0j0 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t0
private theorem n12083_0_0j1 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t1
private theorem n12083_0_0j2 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t2
private theorem n12083_0_0j3 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t3
private theorem n12083_0_0j5 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t5
private theorem n12083_0_0j6 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12083_0_0v (fun _ => activeSpan140) n12083_0_0t6
private theorem n12083_0_0j7 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t7
private theorem n12083_0_0j8 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t8
private theorem n12083_0_0j9 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12083_0_0v (by simp) n12083_0_0t9
private theorem n12083_0_0j4 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12083_valid endpointValue12084_valid endpointPass12083_4
private theorem n12083_0_0j10 : SpanFeatureComponent (atomOwner ⟨12083,by decide⟩) 140 (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) (⟨147551541,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12083_valid endpointValue12084_valid endpointPass12083_10
theorem atomReplay12083 : Numerics.SpanFeatureBounds (atomOwner ⟨12083,by decide⟩) (atomSpan ⟨12083,by decide⟩) (atomLeft ⟨12083,by decide⟩) (atomRight ⟨12083,by decide⟩) := by
  have hs : atomSpan ⟨12083,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12083,by decide⟩ = (⟨6374145827,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12083,by decide⟩ = (⟨147551541,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12083_0_0j0
  · exact n12083_0_0j1
  · exact n12083_0_0j2
  · exact n12083_0_0j3
  · exact n12083_0_0j4
  · exact n12083_0_0j5
  · exact n12083_0_0j6
  · exact n12083_0_0j7
  · exact n12083_0_0j8
  · exact n12083_0_0j9
  · exact n12083_0_0j10
private theorem n12084_0_0j0 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t0
private theorem n12084_0_0j1 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t1
private theorem n12084_0_0j2 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t2
private theorem n12084_0_0j3 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t3
private theorem n12084_0_0j5 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t5
private theorem n12084_0_0j6 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12084_0_0v (fun _ => activeSpan140) n12084_0_0t6
private theorem n12084_0_0j7 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t7
private theorem n12084_0_0j8 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t8
private theorem n12084_0_0j9 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12084_0_0v (by simp) n12084_0_0t9
private theorem n12084_0_0j4 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12084_valid endpointValue12085_valid endpointPass12084_4
private theorem n12084_0_0j10 : SpanFeatureComponent (atomOwner ⟨12084,by decide⟩) 140 (⟨147551541,209715200,by decide,by decide⟩ : ℚ) (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12084_valid endpointValue12085_valid endpointPass12084_10
theorem atomReplay12084 : Numerics.SpanFeatureBounds (atomOwner ⟨12084,by decide⟩) (atomSpan ⟨12084,by decide⟩) (atomLeft ⟨12084,by decide⟩) (atomRight ⟨12084,by decide⟩) := by
  have hs : atomSpan ⟨12084,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12084,by decide⟩ = (⟨147551541,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12084,by decide⟩ = (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12084_0_0j0
  · exact n12084_0_0j1
  · exact n12084_0_0j2
  · exact n12084_0_0j3
  · exact n12084_0_0j4
  · exact n12084_0_0j5
  · exact n12084_0_0j6
  · exact n12084_0_0j7
  · exact n12084_0_0j8
  · exact n12084_0_0j9
  · exact n12084_0_0j10
private theorem n12085_0_0j0 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t0
private theorem n12085_0_0j1 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t1
private theorem n12085_0_0j2 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t2
private theorem n12085_0_0j3 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t3
private theorem n12085_0_0j5 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t5
private theorem n12085_0_0j6 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12085_0_0v (fun _ => activeSpan140) n12085_0_0t6
private theorem n12085_0_0j7 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t7
private theorem n12085_0_0j8 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t8
private theorem n12085_0_0j9 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12085_0_0v (by simp) n12085_0_0t9
private theorem n12085_0_0j4 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12085_valid endpointValue12086_valid endpointPass12085_4
private theorem n12085_0_0j10 : SpanFeatureComponent (atomOwner ⟨12085,by decide⟩) 140 (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) (⟨99599807,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12085_valid endpointValue12086_valid endpointPass12085_10
theorem atomReplay12085 : Numerics.SpanFeatureBounds (atomOwner ⟨12085,by decide⟩) (atomSpan ⟨12085,by decide⟩) (atomLeft ⟨12085,by decide⟩) (atomRight ⟨12085,by decide⟩) := by
  have hs : atomSpan ⟨12085,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12085,by decide⟩ = (⟨31871535893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12085,by decide⟩ = (⟨99599807,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12085_0_0j0
  · exact n12085_0_0j1
  · exact n12085_0_0j2
  · exact n12085_0_0j3
  · exact n12085_0_0j4
  · exact n12085_0_0j5
  · exact n12085_0_0j6
  · exact n12085_0_0j7
  · exact n12085_0_0j8
  · exact n12085_0_0j9
  · exact n12085_0_0j10
private theorem n12086_0_0j0 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t0
private theorem n12086_0_0j1 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t1
private theorem n12086_0_0j2 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t2
private theorem n12086_0_0j3 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t3
private theorem n12086_0_0j5 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t5
private theorem n12086_0_0j6 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12086_0_0v (fun _ => activeSpan140) n12086_0_0t6
private theorem n12086_0_0j7 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t7
private theorem n12086_0_0j8 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t8
private theorem n12086_0_0j9 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12086_0_0v (by simp) n12086_0_0t9
private theorem n12086_0_0j4 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12086_valid endpointValue12087_valid endpointPass12086_4
private theorem n12086_0_0j10 : SpanFeatureComponent (atomOwner ⟨12086,by decide⟩) 140 (⟨99599807,141557760,by decide,by decide⟩ : ℚ) (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12086_valid endpointValue12087_valid endpointPass12086_10
theorem atomReplay12086 : Numerics.SpanFeatureBounds (atomOwner ⟨12086,by decide⟩) (atomSpan ⟨12086,by decide⟩) (atomLeft ⟨12086,by decide⟩) (atomRight ⟨12086,by decide⟩) := by
  have hs : atomSpan ⟨12086,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12086,by decide⟩ = (⟨99599807,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12086,by decide⟩ = (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12086_0_0j0
  · exact n12086_0_0j1
  · exact n12086_0_0j2
  · exact n12086_0_0j3
  · exact n12086_0_0j4
  · exact n12086_0_0j5
  · exact n12086_0_0j6
  · exact n12086_0_0j7
  · exact n12086_0_0j8
  · exact n12086_0_0j9
  · exact n12086_0_0j10
private theorem n12087_0_0j0 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t0
private theorem n12087_0_0j1 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t1
private theorem n12087_0_0j2 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t2
private theorem n12087_0_0j3 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t3
private theorem n12087_0_0j5 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t5
private theorem n12087_0_0j6 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12087_0_0v (fun _ => activeSpan140) n12087_0_0t6
private theorem n12087_0_0j7 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t7
private theorem n12087_0_0j8 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t8
private theorem n12087_0_0j9 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12087_0_0v (by simp) n12087_0_0t9
private theorem n12087_0_0j4 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12087_valid endpointValue12088_valid endpointPass12087_4
private theorem n12087_0_0j10 : SpanFeatureComponent (atomOwner ⟨12087,by decide⟩) 140 (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12087_valid endpointValue12088_valid endpointPass12087_10
theorem atomReplay12087 : Numerics.SpanFeatureBounds (atomOwner ⟨12087,by decide⟩) (atomSpan ⟨12087,by decide⟩) (atomLeft ⟨12087,by decide⟩) (atomRight ⟨12087,by decide⟩) := by
  have hs : atomSpan ⟨12087,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12087,by decide⟩ = (⟨1180457033,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12087,by decide⟩ = (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12087_0_0j0
  · exact n12087_0_0j1
  · exact n12087_0_0j2
  · exact n12087_0_0j3
  · exact n12087_0_0j4
  · exact n12087_0_0j5
  · exact n12087_0_0j6
  · exact n12087_0_0j7
  · exact n12087_0_0j8
  · exact n12087_0_0j9
  · exact n12087_0_0j10
private theorem n12088_0_0j0 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t0
private theorem n12088_0_0j1 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t1
private theorem n12088_0_0j2 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t2
private theorem n12088_0_0j3 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t3
private theorem n12088_0_0j5 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t5
private theorem n12088_0_0j6 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12088_0_0v (fun _ => activeSpan140) n12088_0_0t6
private theorem n12088_0_0j7 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t7
private theorem n12088_0_0j8 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t8
private theorem n12088_0_0j9 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12088_0_0v (by simp) n12088_0_0t9
private theorem n12088_0_0j4 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12088_valid endpointValue12089_valid endpointPass12088_4
private theorem n12088_0_0j10 : SpanFeatureComponent (atomOwner ⟨12088,by decide⟩) 140 (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12088_valid endpointValue12089_valid endpointPass12088_10
theorem atomReplay12088 : Numerics.SpanFeatureBounds (atomOwner ⟨12088,by decide⟩) (atomSpan ⟨12088,by decide⟩) (atomLeft ⟨12088,by decide⟩) (atomRight ⟨12088,by decide⟩) := by
  have hs : atomSpan ⟨12088,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12088,by decide⟩ = (⟨796818521,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12088,by decide⟩ = (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12088_0_0j0
  · exact n12088_0_0j1
  · exact n12088_0_0j2
  · exact n12088_0_0j3
  · exact n12088_0_0j4
  · exact n12088_0_0j5
  · exact n12088_0_0j6
  · exact n12088_0_0j7
  · exact n12088_0_0j8
  · exact n12088_0_0j9
  · exact n12088_0_0j10
private theorem n12089_0_0j0 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t0
private theorem n12089_0_0j1 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t1
private theorem n12089_0_0j2 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t2
private theorem n12089_0_0j3 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t3
private theorem n12089_0_0j5 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t5
private theorem n12089_0_0j6 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12089_0_0v (fun _ => activeSpan140) n12089_0_0t6
private theorem n12089_0_0j7 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t7
private theorem n12089_0_0j8 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t8
private theorem n12089_0_0j9 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12089_0_0v (by simp) n12089_0_0t9
private theorem n12089_0_0j4 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12089_valid endpointValue12090_valid endpointPass12089_4
private theorem n12089_0_0j10 : SpanFeatureComponent (atomOwner ⟨12089,by decide⟩) 140 (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) (⟨2305667,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12089_valid endpointValue12090_valid endpointPass12089_10
theorem atomReplay12089 : Numerics.SpanFeatureBounds (atomOwner ⟨12089,by decide⟩) (atomSpan ⟨12089,by decide⟩) (atomLeft ⟨12089,by decide⟩) (atomRight ⟨12089,by decide⟩) := by
  have hs : atomSpan ⟨12089,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12089,by decide⟩ = (⟨31873141081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12089,by decide⟩ = (⟨2305667,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12089_0_0j0
  · exact n12089_0_0j1
  · exact n12089_0_0j2
  · exact n12089_0_0j3
  · exact n12089_0_0j4
  · exact n12089_0_0j5
  · exact n12089_0_0j6
  · exact n12089_0_0j7
  · exact n12089_0_0j8
  · exact n12089_0_0j9
  · exact n12089_0_0j10
private theorem n12090_0_0j0 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t0
private theorem n12090_0_0j1 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t1
private theorem n12090_0_0j2 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t2
private theorem n12090_0_0j3 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t3
private theorem n12090_0_0j5 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t5
private theorem n12090_0_0j6 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12090_0_0v (fun _ => activeSpan140) n12090_0_0t6
private theorem n12090_0_0j7 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t7
private theorem n12090_0_0j8 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t8
private theorem n12090_0_0j9 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12090_0_0v (by simp) n12090_0_0t9
private theorem n12090_0_0j4 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12090_valid endpointValue12091_valid endpointPass12090_4
private theorem n12090_0_0j10 : SpanFeatureComponent (atomOwner ⟨12090,by decide⟩) 140 (⟨2305667,3276800,by decide,by decide⟩ : ℚ) (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12090_valid endpointValue12091_valid endpointPass12090_10
theorem atomReplay12090 : Numerics.SpanFeatureBounds (atomOwner ⟨12090,by decide⟩) (atomSpan ⟨12090,by decide⟩) (atomLeft ⟨12090,by decide⟩) (atomRight ⟨12090,by decide⟩) := by
  have hs : atomSpan ⟨12090,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12090,by decide⟩ = (⟨2305667,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12090,by decide⟩ = (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12090_0_0j0
  · exact n12090_0_0j1
  · exact n12090_0_0j2
  · exact n12090_0_0j3
  · exact n12090_0_0j4
  · exact n12090_0_0j5
  · exact n12090_0_0j6
  · exact n12090_0_0j7
  · exact n12090_0_0j8
  · exact n12090_0_0j9
  · exact n12090_0_0j10
private theorem n12091_0_0j0 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t0
private theorem n12091_0_0j1 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t1
private theorem n12091_0_0j2 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t2
private theorem n12091_0_0j3 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t3
private theorem n12091_0_0j5 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t5
private theorem n12091_0_0j6 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12091_0_0v (fun _ => activeSpan140) n12091_0_0t6
private theorem n12091_0_0j7 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t7
private theorem n12091_0_0j8 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t8
private theorem n12091_0_0j9 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12091_0_0v (by simp) n12091_0_0t9
private theorem n12091_0_0j4 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12091_valid endpointValue12092_valid endpointPass12091_4
private theorem n12091_0_0j10 : SpanFeatureComponent (atomOwner ⟨12091,by decide⟩) 140 (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12091_valid endpointValue12092_valid endpointPass12091_10
theorem atomReplay12091 : Numerics.SpanFeatureBounds (atomOwner ⟨12091,by decide⟩) (atomSpan ⟨12091,by decide⟩) (atomLeft ⟨12091,by decide⟩) (atomRight ⟨12091,by decide⟩) := by
  have hs : atomSpan ⟨12091,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12091,by decide⟩ = (⟨6374787883,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12091,by decide⟩ = (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12091_0_0j0
  · exact n12091_0_0j1
  · exact n12091_0_0j2
  · exact n12091_0_0j3
  · exact n12091_0_0j4
  · exact n12091_0_0j5
  · exact n12091_0_0j6
  · exact n12091_0_0j7
  · exact n12091_0_0j8
  · exact n12091_0_0j9
  · exact n12091_0_0j10
private theorem n12092_0_0j0 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t0
private theorem n12092_0_0j1 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t1
private theorem n12092_0_0j2 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t2
private theorem n12092_0_0j3 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t3
private theorem n12092_0_0j5 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t5
private theorem n12092_0_0j6 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12092_0_0v (fun _ => activeSpan140) n12092_0_0t6
private theorem n12092_0_0j7 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t7
private theorem n12092_0_0j8 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t8
private theorem n12092_0_0j9 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12092_0_0v (by simp) n12092_0_0t9
private theorem n12092_0_0j4 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12092_valid endpointValue12093_valid endpointPass12092_4
private theorem n12092_0_0j10 : SpanFeatureComponent (atomOwner ⟨12092,by decide⟩) 140 (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) (⟨236109147,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12092_valid endpointValue12093_valid endpointPass12092_10
theorem atomReplay12092 : Numerics.SpanFeatureBounds (atomOwner ⟨12092,by decide⟩) (atomSpan ⟨12092,by decide⟩) (atomLeft ⟨12092,by decide⟩) (atomRight ⟨12092,by decide⟩) := by
  have hs : atomSpan ⟨12092,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12092,by decide⟩ = (⟨3984292187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12092,by decide⟩ = (⟨236109147,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12092_0_0j0
  · exact n12092_0_0j1
  · exact n12092_0_0j2
  · exact n12092_0_0j3
  · exact n12092_0_0j4
  · exact n12092_0_0j5
  · exact n12092_0_0j6
  · exact n12092_0_0j7
  · exact n12092_0_0j8
  · exact n12092_0_0j9
  · exact n12092_0_0j10
private theorem n12093_0_0j0 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t0
private theorem n12093_0_0j1 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t1
private theorem n12093_0_0j2 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t2
private theorem n12093_0_0j3 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t3
private theorem n12093_0_0j5 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t5
private theorem n12093_0_0j6 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12093_0_0v (fun _ => activeSpan140) n12093_0_0t6
private theorem n12093_0_0j7 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t7
private theorem n12093_0_0j8 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t8
private theorem n12093_0_0j9 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12093_0_0v (by simp) n12093_0_0t9
private theorem n12093_0_0j4 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12093_valid endpointValue12094_valid endpointPass12093_4
private theorem n12093_0_0j10 : SpanFeatureComponent (atomOwner ⟨12093,by decide⟩) 140 (⟨236109147,335544320,by decide,by decide⟩ : ℚ) (⟨498048929,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12093_valid endpointValue12094_valid endpointPass12093_10
theorem atomReplay12093 : Numerics.SpanFeatureBounds (atomOwner ⟨12093,by decide⟩) (atomSpan ⟨12093,by decide⟩) (atomLeft ⟨12093,by decide⟩) (atomRight ⟨12093,by decide⟩) := by
  have hs : atomSpan ⟨12093,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12093,by decide⟩ = (⟨236109147,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12093,by decide⟩ = (⟨498048929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12093_0_0j0
  · exact n12093_0_0j1
  · exact n12093_0_0j2
  · exact n12093_0_0j3
  · exact n12093_0_0j4
  · exact n12093_0_0j5
  · exact n12093_0_0j6
  · exact n12093_0_0j7
  · exact n12093_0_0j8
  · exact n12093_0_0j9
  · exact n12093_0_0j10
private theorem n12094_0_0j0 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t0
private theorem n12094_0_0j1 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t1
private theorem n12094_0_0j2 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t2
private theorem n12094_0_0j3 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t3
private theorem n12094_0_0j5 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t5
private theorem n12094_0_0j6 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12094_0_0v (fun _ => activeSpan140) n12094_0_0t6
private theorem n12094_0_0j7 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t7
private theorem n12094_0_0j8 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t8
private theorem n12094_0_0j9 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12094_0_0v (by simp) n12094_0_0t9
private theorem n12094_0_0j4 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12094_valid endpointValue12095_valid endpointPass12094_4
private theorem n12094_0_0j10 : SpanFeatureComponent (atomOwner ⟨12094,by decide⟩) 140 (⟨498048929,707788800,by decide,by decide⟩ : ℚ) (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12094_valid endpointValue12095_valid endpointPass12094_10
theorem atomReplay12094 : Numerics.SpanFeatureBounds (atomOwner ⟨12094,by decide⟩) (atomSpan ⟨12094,by decide⟩) (atomLeft ⟨12094,by decide⟩) (atomRight ⟨12094,by decide⟩) := by
  have hs : atomSpan ⟨12094,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12094,by decide⟩ = (⟨498048929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12094,by decide⟩ = (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12094_0_0j0
  · exact n12094_0_0j1
  · exact n12094_0_0j2
  · exact n12094_0_0j3
  · exact n12094_0_0j4
  · exact n12094_0_0j5
  · exact n12094_0_0j6
  · exact n12094_0_0j7
  · exact n12094_0_0j8
  · exact n12094_0_0j9
  · exact n12094_0_0j10
private theorem n12095_0_0j0 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t0
private theorem n12095_0_0j1 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t1
private theorem n12095_0_0j2 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t2
private theorem n12095_0_0j3 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t3
private theorem n12095_0_0j5 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t5
private theorem n12095_0_0j6 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12095_0_0v (fun _ => activeSpan140) n12095_0_0t6
private theorem n12095_0_0j7 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t7
private theorem n12095_0_0j8 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t8
private theorem n12095_0_0j9 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12095_0_0v (by simp) n12095_0_0t9
private theorem n12095_0_0j4 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12095_valid endpointValue12096_valid endpointPass12095_4
private theorem n12095_0_0j10 : SpanFeatureComponent (atomOwner ⟨12095,by decide⟩) 140 (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) (⟨29514743,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12095_valid endpointValue12096_valid endpointPass12095_10
theorem atomReplay12095 : Numerics.SpanFeatureBounds (atomOwner ⟨12095,by decide⟩) (atomSpan ⟨12095,by decide⟩) (atomLeft ⟨12095,by decide⟩) (atomRight ⟨12095,by decide⟩) := by
  have hs : atomSpan ⟨12095,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12095,by decide⟩ = (⟨31875527323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12095,by decide⟩ = (⟨29514743,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12095_0_0j0
  · exact n12095_0_0j1
  · exact n12095_0_0j2
  · exact n12095_0_0j3
  · exact n12095_0_0j4
  · exact n12095_0_0j5
  · exact n12095_0_0j6
  · exact n12095_0_0j7
  · exact n12095_0_0j8
  · exact n12095_0_0j9
  · exact n12095_0_0j10

theorem replayPart377 : CoversIndices AtomReplayed 12064 12096 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12064 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12064
  · intro h
    exact atomReplay12065
  · intro h
    exact atomReplay12066
  · intro h
    exact atomReplay12067
  · intro h
    exact atomReplay12068
  · intro h
    exact atomReplay12069
  · intro h
    exact atomReplay12070
  · intro h
    exact atomReplay12071
  · intro h
    exact atomReplay12072
  · intro h
    exact atomReplay12073
  · intro h
    exact atomReplay12074
  · intro h
    exact atomReplay12075
  · intro h
    exact atomReplay12076
  · intro h
    exact atomReplay12077
  · intro h
    exact atomReplay12078
  · intro h
    exact atomReplay12079
  · intro h
    exact atomReplay12080
  · intro h
    exact atomReplay12081
  · intro h
    exact atomReplay12082
  · intro h
    exact atomReplay12083
  · intro h
    exact atomReplay12084
  · intro h
    exact atomReplay12085
  · intro h
    exact atomReplay12086
  · intro h
    exact atomReplay12087
  · intro h
    exact atomReplay12088
  · intro h
    exact atomReplay12089
  · intro h
    exact atomReplay12090
  · intro h
    exact atomReplay12091
  · intro h
    exact atomReplay12092
  · intro h
    exact atomReplay12093
  · intro h
    exact atomReplay12094
  · intro h
    exact atomReplay12095
end Frankl.CertificateFeature
