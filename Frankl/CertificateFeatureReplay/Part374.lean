import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part374
import Frankl.CertificateFeatureReplay.Part372
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11968_0_0j0 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t0
private theorem n11968_0_0j1 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t1
private theorem n11968_0_0j2 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t2
private theorem n11968_0_0j3 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t3
private theorem n11968_0_0j5 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t5
private theorem n11968_0_0j6 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11968_0_0v (fun _ => activeSpan140) n11968_0_0t6
private theorem n11968_0_0j7 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t7
private theorem n11968_0_0j8 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t8
private theorem n11968_0_0j9 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11968_0_0v (by simp) n11968_0_0t9
private theorem n11968_0_0j4 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11968_valid endpointValue11969_valid endpointPass11968_4
private theorem n11968_0_0j10 : SpanFeatureComponent (atomOwner ⟨11968,by decide⟩) 140 (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11968_valid endpointValue11969_valid endpointPass11968_10
theorem atomReplay11968 : Numerics.SpanFeatureBounds (atomOwner ⟨11968,by decide⟩) (atomSpan ⟨11968,by decide⟩) (atomLeft ⟨11968,by decide⟩) (atomRight ⟨11968,by decide⟩) := by
  have hs : atomSpan ⟨11968,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11968,by decide⟩ = (⟨795532493,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11968,by decide⟩ = (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11968_0_0j0
  · exact n11968_0_0j1
  · exact n11968_0_0j2
  · exact n11968_0_0j3
  · exact n11968_0_0j4
  · exact n11968_0_0j5
  · exact n11968_0_0j6
  · exact n11968_0_0j7
  · exact n11968_0_0j8
  · exact n11968_0_0j9
  · exact n11968_0_0j10
private theorem n11969_0_0j0 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t0
private theorem n11969_0_0j1 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t1
private theorem n11969_0_0j2 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t2
private theorem n11969_0_0j3 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t3
private theorem n11969_0_0j5 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t5
private theorem n11969_0_0j6 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11969_0_0v (fun _ => activeSpan140) n11969_0_0t6
private theorem n11969_0_0j7 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t7
private theorem n11969_0_0j8 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t8
private theorem n11969_0_0j9 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11969_0_0v (by simp) n11969_0_0t9
private theorem n11969_0_0j4 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11969_valid endpointValue11970_valid endpointPass11969_4
private theorem n11969_0_0j10 : SpanFeatureComponent (atomOwner ⟨11969,by decide⟩) 140 (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) (⟨281,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11969_valid endpointValue11970_valid endpointPass11969_10
theorem atomReplay11969 : Numerics.SpanFeatureBounds (atomOwner ⟨11969,by decide⟩) (atomSpan ⟨11969,by decide⟩) (atomLeft ⟨11969,by decide⟩) (atomRight ⟨11969,by decide⟩) := by
  have hs : atomSpan ⟨11969,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11969,by decide⟩ = (⟨31821742081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11969,by decide⟩ = (⟨281,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11969_0_0j0
  · exact n11969_0_0j1
  · exact n11969_0_0j2
  · exact n11969_0_0j3
  · exact n11969_0_0j4
  · exact n11969_0_0j5
  · exact n11969_0_0j6
  · exact n11969_0_0j7
  · exact n11969_0_0j8
  · exact n11969_0_0j9
  · exact n11969_0_0j10
private theorem n11970_0_0j0 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t0
private theorem n11970_0_0j1 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t1
private theorem n11970_0_0j2 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t2
private theorem n11970_0_0j3 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t3
private theorem n11970_0_0j5 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t5
private theorem n11970_0_0j6 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11970_0_0v (fun _ => activeSpan140) n11970_0_0t6
private theorem n11970_0_0j7 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t7
private theorem n11970_0_0j8 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t8
private theorem n11970_0_0j9 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11970_0_0v (by simp) n11970_0_0t9
private theorem n11970_0_0j4 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11970_valid endpointValue11971_valid endpointPass11970_4
private theorem n11970_0_0j10 : SpanFeatureComponent (atomOwner ⟨11970,by decide⟩) 140 (⟨281,400,by decide,by decide⟩ : ℚ) (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11970_valid endpointValue11971_valid endpointPass11970_10
theorem atomReplay11970 : Numerics.SpanFeatureBounds (atomOwner ⟨11970,by decide⟩) (atomSpan ⟨11970,by decide⟩) (atomLeft ⟨11970,by decide⟩) (atomRight ⟨11970,by decide⟩) := by
  have hs : atomSpan ⟨11970,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11970,by decide⟩ = (⟨281,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11970,by decide⟩ = (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11970_0_0j0
  · exact n11970_0_0j1
  · exact n11970_0_0j2
  · exact n11970_0_0j3
  · exact n11970_0_0j4
  · exact n11970_0_0j5
  · exact n11970_0_0j6
  · exact n11970_0_0j7
  · exact n11970_0_0j8
  · exact n11970_0_0j9
  · exact n11970_0_0j10
private theorem n11971_0_0j0 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t0
private theorem n11971_0_0j1 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t1
private theorem n11971_0_0j2 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t2
private theorem n11971_0_0j3 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t3
private theorem n11971_0_0j5 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t5
private theorem n11971_0_0j6 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11971_0_0v (fun _ => activeSpan140) n11971_0_0t6
private theorem n11971_0_0j7 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t7
private theorem n11971_0_0j8 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t8
private theorem n11971_0_0j9 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11971_0_0v (by simp) n11971_0_0t9
private theorem n11971_0_0j4 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11971_valid endpointValue11972_valid endpointPass11971_4
private theorem n11971_0_0j10 : SpanFeatureComponent (atomOwner ⟨11971,by decide⟩) 140 (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11971_valid endpointValue11972_valid endpointPass11971_10
theorem atomReplay11971 : Numerics.SpanFeatureBounds (atomOwner ⟨11971,by decide⟩) (atomSpan ⟨11971,by decide⟩) (atomLeft ⟨11971,by decide⟩) (atomRight ⟨11971,by decide⟩) := by
  have hs : atomSpan ⟨11971,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11971,by decide⟩ = (⟨6364525363,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11971,by decide⟩ = (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11971_0_0j0
  · exact n11971_0_0j1
  · exact n11971_0_0j2
  · exact n11971_0_0j3
  · exact n11971_0_0j4
  · exact n11971_0_0j5
  · exact n11971_0_0j6
  · exact n11971_0_0j7
  · exact n11971_0_0j8
  · exact n11971_0_0j9
  · exact n11971_0_0j10
private theorem n11972_0_0j0 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t0
private theorem n11972_0_0j1 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t1
private theorem n11972_0_0j2 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t2
private theorem n11972_0_0j3 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t3
private theorem n11972_0_0j5 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t5
private theorem n11972_0_0j6 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11972_0_0v (fun _ => activeSpan140) n11972_0_0t6
private theorem n11972_0_0j7 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t7
private theorem n11972_0_0j8 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t8
private theorem n11972_0_0j9 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11972_0_0v (by simp) n11972_0_0t9
private theorem n11972_0_0j4 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11972_valid endpointValue11973_valid endpointPass11972_4
private theorem n11972_0_0j10 : SpanFeatureComponent (atomOwner ⟨11972,by decide⟩) 140 (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) (⟨47145943,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11972_valid endpointValue11973_valid endpointPass11972_10
theorem atomReplay11972 : Numerics.SpanFeatureBounds (atomOwner ⟨11972,by decide⟩) (atomSpan ⟨11972,by decide⟩) (atomLeft ⟨11972,by decide⟩) (atomRight ⟨11972,by decide⟩) := by
  have hs : atomSpan ⟨11972,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11972,by decide⟩ = (⟨3977883647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11972,by decide⟩ = (⟨47145943,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11972_0_0j0
  · exact n11972_0_0j1
  · exact n11972_0_0j2
  · exact n11972_0_0j3
  · exact n11972_0_0j4
  · exact n11972_0_0j5
  · exact n11972_0_0j6
  · exact n11972_0_0j7
  · exact n11972_0_0j8
  · exact n11972_0_0j9
  · exact n11972_0_0j10
private theorem n11973_0_0j0 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t0
private theorem n11973_0_0j1 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t1
private theorem n11973_0_0j2 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t2
private theorem n11973_0_0j3 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t3
private theorem n11973_0_0j5 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t5
private theorem n11973_0_0j6 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11973_0_0v (fun _ => activeSpan140) n11973_0_0t6
private theorem n11973_0_0j7 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t7
private theorem n11973_0_0j8 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t8
private theorem n11973_0_0j9 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11973_0_0v (by simp) n11973_0_0t9
private theorem n11973_0_0j4 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11973_valid endpointValue11974_valid endpointPass11973_4
private theorem n11973_0_0j10 : SpanFeatureComponent (atomOwner ⟨11973,by decide⟩) 140 (⟨47145943,67108864,by decide,by decide⟩ : ℚ) (⟨497249279,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11973_valid endpointValue11974_valid endpointPass11973_10
theorem atomReplay11973 : Numerics.SpanFeatureBounds (atomOwner ⟨11973,by decide⟩) (atomSpan ⟨11973,by decide⟩) (atomLeft ⟨11973,by decide⟩) (atomRight ⟨11973,by decide⟩) := by
  have hs : atomSpan ⟨11973,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11973,by decide⟩ = (⟨47145943,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11973,by decide⟩ = (⟨497249279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11973_0_0j0
  · exact n11973_0_0j1
  · exact n11973_0_0j2
  · exact n11973_0_0j3
  · exact n11973_0_0j4
  · exact n11973_0_0j5
  · exact n11973_0_0j6
  · exact n11973_0_0j7
  · exact n11973_0_0j8
  · exact n11973_0_0j9
  · exact n11973_0_0j10
private theorem n11974_0_0j0 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t0
private theorem n11974_0_0j1 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t1
private theorem n11974_0_0j2 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t2
private theorem n11974_0_0j3 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t3
private theorem n11974_0_0j5 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t5
private theorem n11974_0_0j6 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11974_0_0v (fun _ => activeSpan140) n11974_0_0t6
private theorem n11974_0_0j7 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t7
private theorem n11974_0_0j8 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t8
private theorem n11974_0_0j9 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11974_0_0v (by simp) n11974_0_0t9
private theorem n11974_0_0j4 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11974_valid endpointValue11975_valid endpointPass11974_4
private theorem n11974_0_0j10 : SpanFeatureComponent (atomOwner ⟨11974,by decide⟩) 140 (⟨497249279,707788800,by decide,by decide⟩ : ℚ) (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11974_valid endpointValue11975_valid endpointPass11974_10
theorem atomReplay11974 : Numerics.SpanFeatureBounds (atomOwner ⟨11974,by decide⟩) (atomSpan ⟨11974,by decide⟩) (atomLeft ⟨11974,by decide⟩) (atomRight ⟨11974,by decide⟩) := by
  have hs : atomSpan ⟨11974,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11974,by decide⟩ = (⟨497249279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11974,by decide⟩ = (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11974_0_0j0
  · exact n11974_0_0j1
  · exact n11974_0_0j2
  · exact n11974_0_0j3
  · exact n11974_0_0j4
  · exact n11974_0_0j5
  · exact n11974_0_0j6
  · exact n11974_0_0j7
  · exact n11974_0_0j8
  · exact n11974_0_0j9
  · exact n11974_0_0j10
private theorem n11975_0_0j0 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t0
private theorem n11975_0_0j1 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t1
private theorem n11975_0_0j2 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t2
private theorem n11975_0_0j3 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t3
private theorem n11975_0_0j5 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t5
private theorem n11975_0_0j6 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11975_0_0v (fun _ => activeSpan140) n11975_0_0t6
private theorem n11975_0_0j7 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t7
private theorem n11975_0_0j8 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t8
private theorem n11975_0_0j9 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11975_0_0v (by simp) n11975_0_0t9
private theorem n11975_0_0j4 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11975_valid endpointValue11976_valid endpointPass11975_4
private theorem n11975_0_0j10 : SpanFeatureComponent (atomOwner ⟨11975,by decide⟩) 140 (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) (⟨29467443,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11975_valid endpointValue11976_valid endpointPass11975_10
theorem atomReplay11975 : Numerics.SpanFeatureBounds (atomOwner ⟨11975,by decide⟩) (atomSpan ⟨11975,by decide⟩) (atomLeft ⟨11975,by decide⟩) (atomRight ⟨11975,by decide⟩) := by
  have hs : atomSpan ⟨11975,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11975,by decide⟩ = (⟨31824396163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11975,by decide⟩ = (⟨29467443,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11975_0_0j0
  · exact n11975_0_0j1
  · exact n11975_0_0j2
  · exact n11975_0_0j3
  · exact n11975_0_0j4
  · exact n11975_0_0j5
  · exact n11975_0_0j6
  · exact n11975_0_0j7
  · exact n11975_0_0j8
  · exact n11975_0_0j9
  · exact n11975_0_0j10
private theorem n11976_0_0j0 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t0
private theorem n11976_0_0j1 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t1
private theorem n11976_0_0j2 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t2
private theorem n11976_0_0j3 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t3
private theorem n11976_0_0j5 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t5
private theorem n11976_0_0j6 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11976_0_0v (fun _ => activeSpan140) n11976_0_0t6
private theorem n11976_0_0j7 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t7
private theorem n11976_0_0j8 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t8
private theorem n11976_0_0j9 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11976_0_0v (by simp) n11976_0_0t9
private theorem n11976_0_0j4 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11976_valid endpointValue11977_valid endpointPass11976_4
private theorem n11976_0_0j10 : SpanFeatureComponent (atomOwner ⟨11976,by decide⟩) 140 (⟨29467443,41943040,by decide,by decide⟩ : ℚ) (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11976_valid endpointValue11977_valid endpointPass11976_10
theorem atomReplay11976 : Numerics.SpanFeatureBounds (atomOwner ⟨11976,by decide⟩) (atomSpan ⟨11976,by decide⟩) (atomLeft ⟨11976,by decide⟩) (atomRight ⟨11976,by decide⟩) := by
  have hs : atomSpan ⟨11976,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11976,by decide⟩ = (⟨29467443,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11976,by decide⟩ = (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11976_0_0j0
  · exact n11976_0_0j1
  · exact n11976_0_0j2
  · exact n11976_0_0j3
  · exact n11976_0_0j4
  · exact n11976_0_0j5
  · exact n11976_0_0j6
  · exact n11976_0_0j7
  · exact n11976_0_0j8
  · exact n11976_0_0j9
  · exact n11976_0_0j10
private theorem n11977_0_0j0 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t0
private theorem n11977_0_0j1 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t1
private theorem n11977_0_0j2 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t2
private theorem n11977_0_0j3 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t3
private theorem n11977_0_0j5 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t5
private theorem n11977_0_0j6 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11977_0_0v (fun _ => activeSpan140) n11977_0_0t6
private theorem n11977_0_0j7 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t7
private theorem n11977_0_0j8 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t8
private theorem n11977_0_0j9 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11977_0_0v (by simp) n11977_0_0t9
private theorem n11977_0_0j4 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11977_valid endpointValue11978_valid endpointPass11977_4
private theorem n11977_0_0j10 : SpanFeatureComponent (atomOwner ⟨11977,by decide⟩) 140 (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) (⟨12431923,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11977_valid endpointValue11978_valid endpointPass11977_10
theorem atomReplay11977 : Numerics.SpanFeatureBounds (atomOwner ⟨11977,by decide⟩) (atomSpan ⟨11977,by decide⟩) (atomLeft ⟨11977,by decide⟩) (atomRight ⟨11977,by decide⟩) := by
  have hs : atomSpan ⟨11977,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11977,by decide⟩ = (⟨31825280681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11977,by decide⟩ = (⟨12431923,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11977_0_0j0
  · exact n11977_0_0j1
  · exact n11977_0_0j2
  · exact n11977_0_0j3
  · exact n11977_0_0j4
  · exact n11977_0_0j5
  · exact n11977_0_0j6
  · exact n11977_0_0j7
  · exact n11977_0_0j8
  · exact n11977_0_0j9
  · exact n11977_0_0j10
private theorem n11978_0_0j0 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t0
private theorem n11978_0_0j1 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t1
private theorem n11978_0_0j2 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t2
private theorem n11978_0_0j3 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t3
private theorem n11978_0_0j5 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t5
private theorem n11978_0_0j6 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11978_0_0v (fun _ => activeSpan140) n11978_0_0t6
private theorem n11978_0_0j7 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t7
private theorem n11978_0_0j8 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t8
private theorem n11978_0_0j9 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11978_0_0v (by simp) n11978_0_0t9
private theorem n11978_0_0j4 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11978_valid endpointValue11979_valid endpointPass11978_4
private theorem n11978_0_0j10 : SpanFeatureComponent (atomOwner ⟨11978,by decide⟩) 140 (⟨12431923,17694720,by decide,by decide⟩ : ℚ) (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11978_valid endpointValue11979_valid endpointPass11978_10
theorem atomReplay11978 : Numerics.SpanFeatureBounds (atomOwner ⟨11978,by decide⟩) (atomSpan ⟨11978,by decide⟩) (atomLeft ⟨11978,by decide⟩) (atomRight ⟨11978,by decide⟩) := by
  have hs : atomSpan ⟨11978,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11978,by decide⟩ = (⟨12431923,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11978,by decide⟩ = (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11978_0_0j0
  · exact n11978_0_0j1
  · exact n11978_0_0j2
  · exact n11978_0_0j3
  · exact n11978_0_0j4
  · exact n11978_0_0j5
  · exact n11978_0_0j6
  · exact n11978_0_0j7
  · exact n11978_0_0j8
  · exact n11978_0_0j9
  · exact n11978_0_0j10
private theorem n11979_0_0j0 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t0
private theorem n11979_0_0j1 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t1
private theorem n11979_0_0j2 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t2
private theorem n11979_0_0j3 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t3
private theorem n11979_0_0j5 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t5
private theorem n11979_0_0j6 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11979_0_0v (fun _ => activeSpan140) n11979_0_0t6
private theorem n11979_0_0j7 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t7
private theorem n11979_0_0j8 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t8
private theorem n11979_0_0j9 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11979_0_0v (by simp) n11979_0_0t9
private theorem n11979_0_0j4 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11979_valid endpointValue11980_valid endpointPass11979_4
private theorem n11979_0_0j10 : SpanFeatureComponent (atomOwner ⟨11979,by decide⟩) 140 (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11979_valid endpointValue11980_valid endpointPass11979_10
theorem atomReplay11979 : Numerics.SpanFeatureBounds (atomOwner ⟨11979,by decide⟩) (atomSpan ⟨11979,by decide⟩) (atomLeft ⟨11979,by decide⟩) (atomRight ⟨11979,by decide⟩) := by
  have hs : atomSpan ⟨11979,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11979,by decide⟩ = (⟨1178746853,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11979,by decide⟩ = (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11979_0_0j0
  · exact n11979_0_0j1
  · exact n11979_0_0j2
  · exact n11979_0_0j3
  · exact n11979_0_0j4
  · exact n11979_0_0j5
  · exact n11979_0_0j6
  · exact n11979_0_0j7
  · exact n11979_0_0j8
  · exact n11979_0_0j9
  · exact n11979_0_0j10
private theorem n11980_0_0j0 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t0
private theorem n11980_0_0j1 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t1
private theorem n11980_0_0j2 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t2
private theorem n11980_0_0j3 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t3
private theorem n11980_0_0j5 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t5
private theorem n11980_0_0j6 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11980_0_0v (fun _ => activeSpan140) n11980_0_0t6
private theorem n11980_0_0j7 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t7
private theorem n11980_0_0j8 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t8
private theorem n11980_0_0j9 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11980_0_0v (by simp) n11980_0_0t9
private theorem n11980_0_0j4 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11980_valid endpointValue11981_valid endpointPass11980_4
private theorem n11980_0_0j10 : SpanFeatureComponent (atomOwner ⟨11980,by decide⟩) 140 (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11980_valid endpointValue11981_valid endpointPass11980_10
theorem atomReplay11980 : Numerics.SpanFeatureBounds (atomOwner ⟨11980,by decide⟩) (atomSpan ⟨11980,by decide⟩) (atomLeft ⟨11980,by decide⟩) (atomRight ⟨11980,by decide⟩) := by
  have hs : atomSpan ⟨11980,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11980,by decide⟩ = (⟨3978325891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11980,by decide⟩ = (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11980_0_0j0
  · exact n11980_0_0j1
  · exact n11980_0_0j2
  · exact n11980_0_0j3
  · exact n11980_0_0j4
  · exact n11980_0_0j5
  · exact n11980_0_0j6
  · exact n11980_0_0j7
  · exact n11980_0_0j8
  · exact n11980_0_0j9
  · exact n11980_0_0j10
private theorem n11981_0_0j0 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t0
private theorem n11981_0_0j1 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t1
private theorem n11981_0_0j2 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t2
private theorem n11981_0_0j3 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t3
private theorem n11981_0_0j5 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t5
private theorem n11981_0_0j6 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11981_0_0v (fun _ => activeSpan140) n11981_0_0t6
private theorem n11981_0_0j7 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t7
private theorem n11981_0_0j8 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t8
private theorem n11981_0_0j9 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11981_0_0v (by simp) n11981_0_0t9
private theorem n11981_0_0j4 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11981_valid endpointValue11982_valid endpointPass11981_4
private theorem n11981_0_0j10 : SpanFeatureComponent (atomOwner ⟨11981,by decide⟩) 140 (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) (⟨18418687,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11981_valid endpointValue11982_valid endpointPass11981_10
theorem atomReplay11981 : Numerics.SpanFeatureBounds (atomOwner ⟨11981,by decide⟩) (atomSpan ⟨11981,by decide⟩) (atomLeft ⟨11981,by decide⟩) (atomRight ⟨11981,by decide⟩) := by
  have hs : atomSpan ⟨11981,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11981,by decide⟩ = (⟨6365409833,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11981,by decide⟩ = (⟨18418687,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11981_0_0j0
  · exact n11981_0_0j1
  · exact n11981_0_0j2
  · exact n11981_0_0j3
  · exact n11981_0_0j4
  · exact n11981_0_0j5
  · exact n11981_0_0j6
  · exact n11981_0_0j7
  · exact n11981_0_0j8
  · exact n11981_0_0j9
  · exact n11981_0_0j10
private theorem n11982_0_0j0 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t0
private theorem n11982_0_0j1 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t1
private theorem n11982_0_0j2 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t2
private theorem n11982_0_0j3 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t3
private theorem n11982_0_0j5 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t5
private theorem n11982_0_0j6 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11982_0_0v (fun _ => activeSpan140) n11982_0_0t6
private theorem n11982_0_0j7 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t7
private theorem n11982_0_0j8 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t8
private theorem n11982_0_0j9 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11982_0_0v (by simp) n11982_0_0t9
private theorem n11982_0_0j4 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11982_valid endpointValue11983_valid endpointPass11982_4
private theorem n11982_0_0j10 : SpanFeatureComponent (atomOwner ⟨11982,by decide⟩) 140 (⟨18418687,26214400,by decide,by decide⟩ : ℚ) (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11982_valid endpointValue11983_valid endpointPass11982_10
theorem atomReplay11982 : Numerics.SpanFeatureBounds (atomOwner ⟨11982,by decide⟩) (atomSpan ⟨11982,by decide⟩) (atomLeft ⟨11982,by decide⟩) (atomRight ⟨11982,by decide⟩) := by
  have hs : atomSpan ⟨11982,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11982,by decide⟩ = (⟨18418687,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11982,by decide⟩ = (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11982_0_0j0
  · exact n11982_0_0j1
  · exact n11982_0_0j2
  · exact n11982_0_0j3
  · exact n11982_0_0j4
  · exact n11982_0_0j5
  · exact n11982_0_0j6
  · exact n11982_0_0j7
  · exact n11982_0_0j8
  · exact n11982_0_0j9
  · exact n11982_0_0j10
private theorem n11983_0_0j0 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t0
private theorem n11983_0_0j1 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t1
private theorem n11983_0_0j2 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t2
private theorem n11983_0_0j3 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t3
private theorem n11983_0_0j5 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t5
private theorem n11983_0_0j6 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11983_0_0v (fun _ => activeSpan140) n11983_0_0t6
private theorem n11983_0_0j7 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t7
private theorem n11983_0_0j8 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t8
private theorem n11983_0_0j9 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11983_0_0v (by simp) n11983_0_0t9
private theorem n11983_0_0j4 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11983_valid endpointValue11984_valid endpointPass11983_4
private theorem n11983_0_0j10 : SpanFeatureComponent (atomOwner ⟨11983,by decide⟩) 140 (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11983_valid endpointValue11984_valid endpointPass11983_10
theorem atomReplay11983 : Numerics.SpanFeatureBounds (atomOwner ⟨11983,by decide⟩) (atomSpan ⟨11983,by decide⟩) (atomLeft ⟨11983,by decide⟩) (atomRight ⟨11983,by decide⟩) := by
  have hs : atomSpan ⟨11983,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11983,by decide⟩ = (⟨6365586607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11983,by decide⟩ = (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11983_0_0j0
  · exact n11983_0_0j1
  · exact n11983_0_0j2
  · exact n11983_0_0j3
  · exact n11983_0_0j4
  · exact n11983_0_0j5
  · exact n11983_0_0j6
  · exact n11983_0_0j7
  · exact n11983_0_0j8
  · exact n11983_0_0j9
  · exact n11983_0_0j10
private theorem n11984_0_0j0 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t0
private theorem n11984_0_0j1 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t1
private theorem n11984_0_0j2 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t2
private theorem n11984_0_0j3 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t3
private theorem n11984_0_0j5 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t5
private theorem n11984_0_0j6 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11984_0_0v (fun _ => activeSpan140) n11984_0_0t6
private theorem n11984_0_0j7 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t7
private theorem n11984_0_0j8 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t8
private theorem n11984_0_0j9 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11984_0_0v (by simp) n11984_0_0t9
private theorem n11984_0_0j4 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11984_valid endpointValue11985_valid endpointPass11984_4
private theorem n11984_0_0j10 : SpanFeatureComponent (atomOwner ⟨11984,by decide⟩) 140 (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11984_valid endpointValue11985_valid endpointPass11984_10
theorem atomReplay11984 : Numerics.SpanFeatureBounds (atomOwner ⟨11984,by decide⟩) (atomSpan ⟨11984,by decide⟩) (atomLeft ⟨11984,by decide⟩) (atomRight ⟨11984,by decide⟩) := by
  have hs : atomSpan ⟨11984,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11984,by decide⟩ = (⟨3978546857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11984,by decide⟩ = (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11984_0_0j0
  · exact n11984_0_0j1
  · exact n11984_0_0j2
  · exact n11984_0_0j3
  · exact n11984_0_0j4
  · exact n11984_0_0j5
  · exact n11984_0_0j6
  · exact n11984_0_0j7
  · exact n11984_0_0j8
  · exact n11984_0_0j9
  · exact n11984_0_0j10
private theorem n11985_0_0j0 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t0
private theorem n11985_0_0j1 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t1
private theorem n11985_0_0j2 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t2
private theorem n11985_0_0j3 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t3
private theorem n11985_0_0j5 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t5
private theorem n11985_0_0j6 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11985_0_0v (fun _ => activeSpan140) n11985_0_0t6
private theorem n11985_0_0j7 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t7
private theorem n11985_0_0j8 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t8
private theorem n11985_0_0j9 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11985_0_0v (by simp) n11985_0_0t9
private theorem n11985_0_0j4 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11985_valid endpointValue11986_valid endpointPass11985_4
private theorem n11985_0_0j10 : SpanFeatureComponent (atomOwner ⟨11985,by decide⟩) 140 (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) (⟨1554163,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11985_valid endpointValue11986_valid endpointPass11985_10
theorem atomReplay11985 : Numerics.SpanFeatureBounds (atomOwner ⟨11985,by decide⟩) (atomSpan ⟨11985,by decide⟩) (atomLeft ⟨11985,by decide⟩) (atomRight ⟨11985,by decide⟩) := by
  have hs : atomSpan ⟨11985,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11985,by decide⟩ = (⟨1178845059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11985,by decide⟩ = (⟨1554163,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11985_0_0j0
  · exact n11985_0_0j1
  · exact n11985_0_0j2
  · exact n11985_0_0j3
  · exact n11985_0_0j4
  · exact n11985_0_0j5
  · exact n11985_0_0j6
  · exact n11985_0_0j7
  · exact n11985_0_0j8
  · exact n11985_0_0j9
  · exact n11985_0_0j10
private theorem n11986_0_0j0 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t0
private theorem n11986_0_0j1 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t1
private theorem n11986_0_0j2 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t2
private theorem n11986_0_0j3 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t3
private theorem n11986_0_0j5 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t5
private theorem n11986_0_0j6 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11986_0_0v (fun _ => activeSpan140) n11986_0_0t6
private theorem n11986_0_0j7 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t7
private theorem n11986_0_0j8 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t8
private theorem n11986_0_0j9 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11986_0_0v (by simp) n11986_0_0t9
private theorem n11986_0_0j4 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11986_valid endpointValue11987_valid endpointPass11986_4
private theorem n11986_0_0j10 : SpanFeatureComponent (atomOwner ⟨11986,by decide⟩) 140 (⟨1554163,2211840,by decide,by decide⟩ : ℚ) (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11986_valid endpointValue11987_valid endpointPass11986_10
theorem atomReplay11986 : Numerics.SpanFeatureBounds (atomOwner ⟨11986,by decide⟩) (atomSpan ⟨11986,by decide⟩) (atomLeft ⟨11986,by decide⟩) (atomRight ⟨11986,by decide⟩) := by
  have hs : atomSpan ⟨11986,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11986,by decide⟩ = (⟨1554163,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11986,by decide⟩ = (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11986_0_0j0
  · exact n11986_0_0j1
  · exact n11986_0_0j2
  · exact n11986_0_0j3
  · exact n11986_0_0j4
  · exact n11986_0_0j5
  · exact n11986_0_0j6
  · exact n11986_0_0j7
  · exact n11986_0_0j8
  · exact n11986_0_0j9
  · exact n11986_0_0j10
private theorem n11987_0_0j0 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t0
private theorem n11987_0_0j1 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t1
private theorem n11987_0_0j2 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t2
private theorem n11987_0_0j3 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t3
private theorem n11987_0_0j5 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t5
private theorem n11987_0_0j6 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11987_0_0v (fun _ => activeSpan140) n11987_0_0t6
private theorem n11987_0_0j7 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t7
private theorem n11987_0_0j8 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t8
private theorem n11987_0_0j9 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11987_0_0v (by simp) n11987_0_0t9
private theorem n11987_0_0j4 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11987_valid endpointValue11988_valid endpointPass11987_4
private theorem n11987_0_0j10 : SpanFeatureComponent (atomOwner ⟨11987,by decide⟩) 140 (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) (⟨29472353,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11987_valid endpointValue11988_valid endpointPass11987_10
theorem atomReplay11987 : Numerics.SpanFeatureBounds (atomOwner ⟨11987,by decide⟩) (atomSpan ⟨11987,by decide⟩) (atomLeft ⟨11987,by decide⟩) (atomRight ⟨11987,by decide⟩) := by
  have hs : atomSpan ⟨11987,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11987,by decide⟩ = (⟨31829699791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11987,by decide⟩ = (⟨29472353,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11987_0_0j0
  · exact n11987_0_0j1
  · exact n11987_0_0j2
  · exact n11987_0_0j3
  · exact n11987_0_0j4
  · exact n11987_0_0j5
  · exact n11987_0_0j6
  · exact n11987_0_0j7
  · exact n11987_0_0j8
  · exact n11987_0_0j9
  · exact n11987_0_0j10
private theorem n11988_0_0j0 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t0
private theorem n11988_0_0j1 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t1
private theorem n11988_0_0j2 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t2
private theorem n11988_0_0j3 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t3
private theorem n11988_0_0j5 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t5
private theorem n11988_0_0j6 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11988_0_0v (fun _ => activeSpan140) n11988_0_0t6
private theorem n11988_0_0j7 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t7
private theorem n11988_0_0j8 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t8
private theorem n11988_0_0j9 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11988_0_0v (by simp) n11988_0_0t9
private theorem n11988_0_0j4 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11988_valid endpointValue11989_valid endpointPass11988_4
private theorem n11988_0_0j10 : SpanFeatureComponent (atomOwner ⟨11988,by decide⟩) 140 (⟨29472353,41943040,by decide,by decide⟩ : ℚ) (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11988_valid endpointValue11989_valid endpointPass11988_10
theorem atomReplay11988 : Numerics.SpanFeatureBounds (atomOwner ⟨11988,by decide⟩) (atomSpan ⟨11988,by decide⟩) (atomLeft ⟨11988,by decide⟩) (atomRight ⟨11988,by decide⟩) := by
  have hs : atomSpan ⟨11988,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11988,by decide⟩ = (⟨29472353,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11988,by decide⟩ = (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11988_0_0j0
  · exact n11988_0_0j1
  · exact n11988_0_0j2
  · exact n11988_0_0j3
  · exact n11988_0_0j4
  · exact n11988_0_0j5
  · exact n11988_0_0j6
  · exact n11988_0_0j7
  · exact n11988_0_0j8
  · exact n11988_0_0j9
  · exact n11988_0_0j10
private theorem n11989_0_0j0 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t0
private theorem n11989_0_0j1 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t1
private theorem n11989_0_0j2 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t2
private theorem n11989_0_0j3 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t3
private theorem n11989_0_0j5 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t5
private theorem n11989_0_0j6 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11989_0_0v (fun _ => activeSpan140) n11989_0_0t6
private theorem n11989_0_0j7 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t7
private theorem n11989_0_0j8 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t8
private theorem n11989_0_0j9 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11989_0_0v (by simp) n11989_0_0t9
private theorem n11989_0_0j4 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11989_valid endpointValue11990_valid endpointPass11989_4
private theorem n11989_0_0j10 : SpanFeatureComponent (atomOwner ⟨11989,by decide⟩) 140 (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) (⟨497359747,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11989_valid endpointValue11990_valid endpointPass11989_10
theorem atomReplay11989 : Numerics.SpanFeatureBounds (atomOwner ⟨11989,by decide⟩) (atomSpan ⟨11989,by decide⟩) (atomLeft ⟨11989,by decide⟩) (atomRight ⟨11989,by decide⟩) := by
  have hs : atomSpan ⟨11989,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11989,by decide⟩ = (⟨31830582581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11989,by decide⟩ = (⟨497359747,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11989_0_0j0
  · exact n11989_0_0j1
  · exact n11989_0_0j2
  · exact n11989_0_0j3
  · exact n11989_0_0j4
  · exact n11989_0_0j5
  · exact n11989_0_0j6
  · exact n11989_0_0j7
  · exact n11989_0_0j8
  · exact n11989_0_0j9
  · exact n11989_0_0j10
private theorem n11990_0_0j0 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t0
private theorem n11990_0_0j1 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t1
private theorem n11990_0_0j2 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t2
private theorem n11990_0_0j3 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t3
private theorem n11990_0_0j5 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t5
private theorem n11990_0_0j6 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11990_0_0v (fun _ => activeSpan140) n11990_0_0t6
private theorem n11990_0_0j7 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t7
private theorem n11990_0_0j8 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t8
private theorem n11990_0_0j9 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11990_0_0v (by simp) n11990_0_0t9
private theorem n11990_0_0j4 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11990_valid endpointValue11991_valid endpointPass11990_4
private theorem n11990_0_0j10 : SpanFeatureComponent (atomOwner ⟨11990,by decide⟩) 140 (⟨497359747,707788800,by decide,by decide⟩ : ℚ) (⟨235788629,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11990_valid endpointValue11991_valid endpointPass11990_10
theorem atomReplay11990 : Numerics.SpanFeatureBounds (atomOwner ⟨11990,by decide⟩) (atomSpan ⟨11990,by decide⟩) (atomLeft ⟨11990,by decide⟩) (atomRight ⟨11990,by decide⟩) := by
  have hs : atomSpan ⟨11990,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11990,by decide⟩ = (⟨497359747,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11990,by decide⟩ = (⟨235788629,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11990_0_0j0
  · exact n11990_0_0j1
  · exact n11990_0_0j2
  · exact n11990_0_0j3
  · exact n11990_0_0j4
  · exact n11990_0_0j5
  · exact n11990_0_0j6
  · exact n11990_0_0j7
  · exact n11990_0_0j8
  · exact n11990_0_0j9
  · exact n11990_0_0j10
private theorem n11991_0_0j0 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t0
private theorem n11991_0_0j1 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t1
private theorem n11991_0_0j2 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t2
private theorem n11991_0_0j3 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t3
private theorem n11991_0_0j5 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t5
private theorem n11991_0_0j6 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11991_0_0v (fun _ => activeSpan140) n11991_0_0t6
private theorem n11991_0_0j7 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t7
private theorem n11991_0_0j8 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t8
private theorem n11991_0_0j9 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11991_0_0v (by simp) n11991_0_0t9
private theorem n11991_0_0j4 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11991_valid endpointValue11992_valid endpointPass11991_4
private theorem n11991_0_0j10 : SpanFeatureComponent (atomOwner ⟨11991,by decide⟩) 140 (⟨235788629,335544320,by decide,by decide⟩ : ℚ) (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11991_valid endpointValue11992_valid endpointPass11991_10
theorem atomReplay11991 : Numerics.SpanFeatureBounds (atomOwner ⟨11991,by decide⟩) (atomSpan ⟨11991,by decide⟩) (atomLeft ⟨11991,by decide⟩) (atomRight ⟨11991,by decide⟩) := by
  have hs : atomSpan ⟨11991,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11991,by decide⟩ = (⟨235788629,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11991,by decide⟩ = (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11991_0_0j0
  · exact n11991_0_0j1
  · exact n11991_0_0j2
  · exact n11991_0_0j3
  · exact n11991_0_0j4
  · exact n11991_0_0j5
  · exact n11991_0_0j6
  · exact n11991_0_0j7
  · exact n11991_0_0j8
  · exact n11991_0_0j9
  · exact n11991_0_0j10
private theorem n11992_0_0j0 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t0
private theorem n11992_0_0j1 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t1
private theorem n11992_0_0j2 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t2
private theorem n11992_0_0j3 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t3
private theorem n11992_0_0j5 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t5
private theorem n11992_0_0j6 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11992_0_0v (fun _ => activeSpan140) n11992_0_0t6
private theorem n11992_0_0j7 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t7
private theorem n11992_0_0j8 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t8
private theorem n11992_0_0j9 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11992_0_0v (by simp) n11992_0_0t9
private theorem n11992_0_0j4 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11992_valid endpointValue11993_valid endpointPass11992_4
private theorem n11992_0_0j10 : SpanFeatureComponent (atomOwner ⟨11992,by decide⟩) 140 (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11992_valid endpointValue11993_valid endpointPass11992_10
theorem atomReplay11992 : Numerics.SpanFeatureBounds (atomOwner ⟨11992,by decide⟩) (atomSpan ⟨11992,by decide⟩) (atomLeft ⟨11992,by decide⟩) (atomRight ⟨11992,by decide⟩) := by
  have hs : atomSpan ⟨11992,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11992,by decide⟩ = (⟨3978988237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11992,by decide⟩ = (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11992_0_0j0
  · exact n11992_0_0j1
  · exact n11992_0_0j2
  · exact n11992_0_0j3
  · exact n11992_0_0j4
  · exact n11992_0_0j5
  · exact n11992_0_0j6
  · exact n11992_0_0j7
  · exact n11992_0_0j8
  · exact n11992_0_0j9
  · exact n11992_0_0j10
private theorem n11993_0_0j0 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t0
private theorem n11993_0_0j1 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t1
private theorem n11993_0_0j2 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t2
private theorem n11993_0_0j3 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t3
private theorem n11993_0_0j5 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t5
private theorem n11993_0_0j6 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11993_0_0v (fun _ => activeSpan140) n11993_0_0t6
private theorem n11993_0_0j7 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t7
private theorem n11993_0_0j8 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t8
private theorem n11993_0_0j9 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11993_0_0v (by simp) n11993_0_0t9
private theorem n11993_0_0j4 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11993_valid endpointValue11994_valid endpointPass11993_4
private theorem n11993_0_0j10 : SpanFeatureComponent (atomOwner ⟨11993,by decide⟩) 140 (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) (⟨2302719,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11993_valid endpointValue11994_valid endpointPass11993_10
theorem atomReplay11993 : Numerics.SpanFeatureBounds (atomOwner ⟨11993,by decide⟩) (atomSpan ⟨11993,by decide⟩) (atomLeft ⟨11993,by decide⟩) (atomRight ⟨11993,by decide⟩) := by
  have hs : atomSpan ⟨11993,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11993,by decide⟩ = (⟨6366469349,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11993,by decide⟩ = (⟨2302719,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11993_0_0j0
  · exact n11993_0_0j1
  · exact n11993_0_0j2
  · exact n11993_0_0j3
  · exact n11993_0_0j4
  · exact n11993_0_0j5
  · exact n11993_0_0j6
  · exact n11993_0_0j7
  · exact n11993_0_0j8
  · exact n11993_0_0j9
  · exact n11993_0_0j10
private theorem n11994_0_0j0 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t0
private theorem n11994_0_0j1 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t1
private theorem n11994_0_0j2 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t2
private theorem n11994_0_0j3 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t3
private theorem n11994_0_0j5 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t5
private theorem n11994_0_0j6 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11994_0_0v (fun _ => activeSpan140) n11994_0_0t6
private theorem n11994_0_0j7 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t7
private theorem n11994_0_0j8 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t8
private theorem n11994_0_0j9 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11994_0_0v (by simp) n11994_0_0t9
private theorem n11994_0_0j4 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11994_valid endpointValue11995_valid endpointPass11994_4
private theorem n11994_0_0j10 : SpanFeatureComponent (atomOwner ⟨11994,by decide⟩) 140 (⟨2302719,3276800,by decide,by decide⟩ : ℚ) (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11994_valid endpointValue11995_valid endpointPass11994_10
theorem atomReplay11994 : Numerics.SpanFeatureBounds (atomOwner ⟨11994,by decide⟩) (atomSpan ⟨11994,by decide⟩) (atomLeft ⟨11994,by decide⟩) (atomRight ⟨11994,by decide⟩) := by
  have hs : atomSpan ⟨11994,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11994,by decide⟩ = (⟨2302719,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11994,by decide⟩ = (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11994_0_0j0
  · exact n11994_0_0j1
  · exact n11994_0_0j2
  · exact n11994_0_0j3
  · exact n11994_0_0j4
  · exact n11994_0_0j5
  · exact n11994_0_0j6
  · exact n11994_0_0j7
  · exact n11994_0_0j8
  · exact n11994_0_0j9
  · exact n11994_0_0j10
private theorem n11995_0_0j0 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t0
private theorem n11995_0_0j1 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t1
private theorem n11995_0_0j2 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t2
private theorem n11995_0_0j3 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t3
private theorem n11995_0_0j5 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t5
private theorem n11995_0_0j6 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11995_0_0v (fun _ => activeSpan140) n11995_0_0t6
private theorem n11995_0_0j7 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t7
private theorem n11995_0_0j8 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t8
private theorem n11995_0_0j9 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11995_0_0v (by simp) n11995_0_0t9
private theorem n11995_0_0j4 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11995_valid endpointValue11996_valid endpointPass11995_4
private theorem n11995_0_0j10 : SpanFeatureComponent (atomOwner ⟨11995,by decide⟩) 140 (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11995_valid endpointValue11996_valid endpointPass11995_10
theorem atomReplay11995 : Numerics.SpanFeatureBounds (atomOwner ⟨11995,by decide⟩) (atomSpan ⟨11995,by decide⟩) (atomLeft ⟨11995,by decide⟩) (atomRight ⟨11995,by decide⟩) := by
  have hs : atomSpan ⟨11995,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11995,by decide⟩ = (⟨31833228023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11995,by decide⟩ = (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11995_0_0j0
  · exact n11995_0_0j1
  · exact n11995_0_0j2
  · exact n11995_0_0j3
  · exact n11995_0_0j4
  · exact n11995_0_0j5
  · exact n11995_0_0j6
  · exact n11995_0_0j7
  · exact n11995_0_0j8
  · exact n11995_0_0j9
  · exact n11995_0_0j10
private theorem n11996_0_0j0 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t0
private theorem n11996_0_0j1 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t1
private theorem n11996_0_0j2 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t2
private theorem n11996_0_0j3 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t3
private theorem n11996_0_0j5 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t5
private theorem n11996_0_0j6 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11996_0_0v (fun _ => activeSpan140) n11996_0_0t6
private theorem n11996_0_0j7 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t7
private theorem n11996_0_0j8 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t8
private theorem n11996_0_0j9 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11996_0_0v (by simp) n11996_0_0t9
private theorem n11996_0_0j4 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11996_valid endpointValue11997_valid endpointPass11996_4
private theorem n11996_0_0j10 : SpanFeatureComponent (atomOwner ⟨11996,by decide⟩) 140 (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11996_valid endpointValue11997_valid endpointPass11996_10
theorem atomReplay11996 : Numerics.SpanFeatureBounds (atomOwner ⟨11996,by decide⟩) (atomSpan ⟨11996,by decide⟩) (atomLeft ⟨11996,by decide⟩) (atomRight ⟨11996,by decide⟩) := by
  have hs : atomSpan ⟨11996,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11996,by decide⟩ = (⟨795841711,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11996,by decide⟩ = (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11996_0_0j0
  · exact n11996_0_0j1
  · exact n11996_0_0j2
  · exact n11996_0_0j3
  · exact n11996_0_0j4
  · exact n11996_0_0j5
  · exact n11996_0_0j6
  · exact n11996_0_0j7
  · exact n11996_0_0j8
  · exact n11996_0_0j9
  · exact n11996_0_0j10
private theorem n11997_0_0j0 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t0
private theorem n11997_0_0j1 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t1
private theorem n11997_0_0j2 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t2
private theorem n11997_0_0j3 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t3
private theorem n11997_0_0j5 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t5
private theorem n11997_0_0j6 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11997_0_0v (fun _ => activeSpan140) n11997_0_0t6
private theorem n11997_0_0j7 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t7
private theorem n11997_0_0j8 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t8
private theorem n11997_0_0j9 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11997_0_0v (by simp) n11997_0_0t9
private theorem n11997_0_0j4 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11997_valid endpointValue11998_valid endpointPass11997_4
private theorem n11997_0_0j10 : SpanFeatureComponent (atomOwner ⟨11997,by decide⟩) 140 (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) (⟨19896593,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11997_valid endpointValue11998_valid endpointPass11997_10
theorem atomReplay11997 : Numerics.SpanFeatureBounds (atomOwner ⟨11997,by decide⟩) (atomSpan ⟨11997,by decide⟩) (atomLeft ⟨11997,by decide⟩) (atomRight ⟨11997,by decide⟩) := by
  have hs : atomSpan ⟨11997,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11997,by decide⟩ = (⟨1179041063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11997,by decide⟩ = (⟨19896593,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11997_0_0j0
  · exact n11997_0_0j1
  · exact n11997_0_0j2
  · exact n11997_0_0j3
  · exact n11997_0_0j4
  · exact n11997_0_0j5
  · exact n11997_0_0j6
  · exact n11997_0_0j7
  · exact n11997_0_0j8
  · exact n11997_0_0j9
  · exact n11997_0_0j10
private theorem n11998_0_0j0 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t0
private theorem n11998_0_0j1 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t1
private theorem n11998_0_0j2 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t2
private theorem n11998_0_0j3 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t3
private theorem n11998_0_0j5 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t5
private theorem n11998_0_0j6 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11998_0_0v (fun _ => activeSpan140) n11998_0_0t6
private theorem n11998_0_0j7 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t7
private theorem n11998_0_0j8 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t8
private theorem n11998_0_0j9 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11998_0_0v (by simp) n11998_0_0t9
private theorem n11998_0_0j4 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11998_valid endpointValue11999_valid endpointPass11998_4
private theorem n11998_0_0j10 : SpanFeatureComponent (atomOwner ⟨11998,by decide⟩) 140 (⟨19896593,28311552,by decide,by decide⟩ : ℚ) (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11998_valid endpointValue11999_valid endpointPass11998_10
theorem atomReplay11998 : Numerics.SpanFeatureBounds (atomOwner ⟨11998,by decide⟩) (atomSpan ⟨11998,by decide⟩) (atomLeft ⟨11998,by decide⟩) (atomRight ⟨11998,by decide⟩) := by
  have hs : atomSpan ⟨11998,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11998,by decide⟩ = (⟨19896593,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11998,by decide⟩ = (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11998_0_0j0
  · exact n11998_0_0j1
  · exact n11998_0_0j2
  · exact n11998_0_0j3
  · exact n11998_0_0j4
  · exact n11998_0_0j5
  · exact n11998_0_0j6
  · exact n11998_0_0j7
  · exact n11998_0_0j8
  · exact n11998_0_0j9
  · exact n11998_0_0j10
private theorem n11999_0_0j0 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t0
private theorem n11999_0_0j1 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t1
private theorem n11999_0_0j2 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t2
private theorem n11999_0_0j3 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t3
private theorem n11999_0_0j5 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t5
private theorem n11999_0_0j6 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11999_0_0v (fun _ => activeSpan140) n11999_0_0t6
private theorem n11999_0_0j7 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t7
private theorem n11999_0_0j8 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t8
private theorem n11999_0_0j9 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11999_0_0v (by simp) n11999_0_0t9
private theorem n11999_0_0j4 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11999_valid endpointValue12000_valid endpointPass11999_4
private theorem n11999_0_0j10 : SpanFeatureComponent (atomOwner ⟨11999,by decide⟩) 140 (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) (⟨147386243,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11999_valid endpointValue12000_valid endpointPass11999_10
theorem atomReplay11999 : Numerics.SpanFeatureBounds (atomOwner ⟨11999,by decide⟩) (atomSpan ⟨11999,by decide⟩) (atomLeft ⟨11999,by decide⟩) (atomRight ⟨11999,by decide⟩) := by
  have hs : atomSpan ⟨11999,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11999,by decide⟩ = (⟨31834988731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11999,by decide⟩ = (⟨147386243,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11999_0_0j0
  · exact n11999_0_0j1
  · exact n11999_0_0j2
  · exact n11999_0_0j3
  · exact n11999_0_0j4
  · exact n11999_0_0j5
  · exact n11999_0_0j6
  · exact n11999_0_0j7
  · exact n11999_0_0j8
  · exact n11999_0_0j9
  · exact n11999_0_0j10

theorem replayPart374 : CoversIndices AtomReplayed 11968 12000 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11968 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11968
  · intro h
    exact atomReplay11969
  · intro h
    exact atomReplay11970
  · intro h
    exact atomReplay11971
  · intro h
    exact atomReplay11972
  · intro h
    exact atomReplay11973
  · intro h
    exact atomReplay11974
  · intro h
    exact atomReplay11975
  · intro h
    exact atomReplay11976
  · intro h
    exact atomReplay11977
  · intro h
    exact atomReplay11978
  · intro h
    exact atomReplay11979
  · intro h
    exact atomReplay11980
  · intro h
    exact atomReplay11981
  · intro h
    exact atomReplay11982
  · intro h
    exact atomReplay11983
  · intro h
    exact atomReplay11984
  · intro h
    exact atomReplay11985
  · intro h
    exact atomReplay11986
  · intro h
    exact atomReplay11987
  · intro h
    exact atomReplay11988
  · intro h
    exact atomReplay11989
  · intro h
    exact atomReplay11990
  · intro h
    exact atomReplay11991
  · intro h
    exact atomReplay11992
  · intro h
    exact atomReplay11993
  · intro h
    exact atomReplay11994
  · intro h
    exact atomReplay11995
  · intro h
    exact atomReplay11996
  · intro h
    exact atomReplay11997
  · intro h
    exact atomReplay11998
  · intro h
    exact atomReplay11999
end Frankl.CertificateFeature
