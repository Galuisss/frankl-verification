import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part372
import Frankl.CertificateFeatureReplay.Part370
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11904_0_0j0 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t0
private theorem n11904_0_0j1 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t1
private theorem n11904_0_0j2 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t2
private theorem n11904_0_0j3 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t3
private theorem n11904_0_0j5 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t5
private theorem n11904_0_0j6 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11904_0_0v (fun _ => activeSpan140) n11904_0_0t6
private theorem n11904_0_0j7 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t7
private theorem n11904_0_0j8 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t8
private theorem n11904_0_0j9 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11904_0_0v (by simp) n11904_0_0t9
private theorem n11904_0_0j4 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11904_valid endpointValue11905_valid endpointPass11904_4
private theorem n11904_0_0j10 : SpanFeatureComponent (atomOwner ⟨11904,by decide⟩) 140 (⟨147191091,209715200,by decide,by decide⟩ : ℚ) (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11904_valid endpointValue11905_valid endpointPass11904_10
theorem atomReplay11904 : Numerics.SpanFeatureBounds (atomOwner ⟨11904,by decide⟩) (atomSpan ⟨11904,by decide⟩) (atomLeft ⟨11904,by decide⟩) (atomRight ⟨11904,by decide⟩) := by
  have hs : atomSpan ⟨11904,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11904,by decide⟩ = (⟨147191091,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11904,by decide⟩ = (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11904_0_0j0
  · exact n11904_0_0j1
  · exact n11904_0_0j2
  · exact n11904_0_0j3
  · exact n11904_0_0j4
  · exact n11904_0_0j5
  · exact n11904_0_0j6
  · exact n11904_0_0j7
  · exact n11904_0_0j8
  · exact n11904_0_0j9
  · exact n11904_0_0j10
private theorem n11905_0_0j0 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t0
private theorem n11905_0_0j1 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t1
private theorem n11905_0_0j2 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t2
private theorem n11905_0_0j3 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t3
private theorem n11905_0_0j5 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t5
private theorem n11905_0_0j6 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11905_0_0v (fun _ => activeSpan140) n11905_0_0t6
private theorem n11905_0_0j7 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t7
private theorem n11905_0_0j8 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t8
private theorem n11905_0_0j9 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11905_0_0v (by simp) n11905_0_0t9
private theorem n11905_0_0j4 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11905_valid endpointValue11906_valid endpointPass11905_4
private theorem n11905_0_0j10 : SpanFeatureComponent (atomOwner ⟨11905,by decide⟩) 140 (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) (⟨24257,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11905_valid endpointValue11906_valid endpointPass11905_10
theorem atomReplay11905 : Numerics.SpanFeatureBounds (atomOwner ⟨11905,by decide⟩) (atomSpan ⟨11905,by decide⟩) (atomLeft ⟨11905,by decide⟩) (atomRight ⟨11905,by decide⟩) := by
  have hs : atomSpan ⟨11905,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11905,by decide⟩ = (⟨31793705153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11905,by decide⟩ = (⟨24257,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11905_0_0j0
  · exact n11905_0_0j1
  · exact n11905_0_0j2
  · exact n11905_0_0j3
  · exact n11905_0_0j4
  · exact n11905_0_0j5
  · exact n11905_0_0j6
  · exact n11905_0_0j7
  · exact n11905_0_0j8
  · exact n11905_0_0j9
  · exact n11905_0_0j10
private theorem n11906_0_0j0 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t0
private theorem n11906_0_0j1 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t1
private theorem n11906_0_0j2 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t2
private theorem n11906_0_0j3 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t3
private theorem n11906_0_0j5 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t5
private theorem n11906_0_0j6 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11906_0_0v (fun _ => activeSpan140) n11906_0_0t6
private theorem n11906_0_0j7 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t7
private theorem n11906_0_0j8 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t8
private theorem n11906_0_0j9 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11906_0_0v (by simp) n11906_0_0t9
private theorem n11906_0_0j4 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11906_valid endpointValue11907_valid endpointPass11906_4
private theorem n11906_0_0j10 : SpanFeatureComponent (atomOwner ⟨11906,by decide⟩) 140 (⟨24257,34560,by decide,by decide⟩ : ℚ) (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11906_valid endpointValue11907_valid endpointPass11906_10
theorem atomReplay11906 : Numerics.SpanFeatureBounds (atomOwner ⟨11906,by decide⟩) (atomSpan ⟨11906,by decide⟩) (atomLeft ⟨11906,by decide⟩) (atomRight ⟨11906,by decide⟩) := by
  have hs : atomSpan ⟨11906,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11906,by decide⟩ = (⟨24257,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11906,by decide⟩ = (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11906_0_0j0
  · exact n11906_0_0j1
  · exact n11906_0_0j2
  · exact n11906_0_0j3
  · exact n11906_0_0j4
  · exact n11906_0_0j5
  · exact n11906_0_0j6
  · exact n11906_0_0j7
  · exact n11906_0_0j8
  · exact n11906_0_0j9
  · exact n11906_0_0j10
private theorem n11907_0_0j0 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t0
private theorem n11907_0_0j1 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t1
private theorem n11907_0_0j2 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t2
private theorem n11907_0_0j3 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t3
private theorem n11907_0_0j5 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t5
private theorem n11907_0_0j6 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11907_0_0v (fun _ => activeSpan140) n11907_0_0t6
private theorem n11907_0_0j7 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t7
private theorem n11907_0_0j8 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t8
private theorem n11907_0_0j9 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11907_0_0v (by simp) n11907_0_0t9
private theorem n11907_0_0j4 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11907_valid endpointValue11908_valid endpointPass11907_4
private theorem n11907_0_0j10 : SpanFeatureComponent (atomOwner ⟨11907,by decide⟩) 140 (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11907_valid endpointValue11908_valid endpointPass11907_10
theorem atomReplay11907 : Numerics.SpanFeatureBounds (atomOwner ⟨11907,by decide⟩) (atomSpan ⟨11907,by decide⟩) (atomLeft ⟨11907,by decide⟩) (atomRight ⟨11907,by decide⟩) := by
  have hs : atomSpan ⟨11907,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11907,by decide⟩ = (⟨1177576493,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11907,by decide⟩ = (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11907_0_0j0
  · exact n11907_0_0j1
  · exact n11907_0_0j2
  · exact n11907_0_0j3
  · exact n11907_0_0j4
  · exact n11907_0_0j5
  · exact n11907_0_0j6
  · exact n11907_0_0j7
  · exact n11907_0_0j8
  · exact n11907_0_0j9
  · exact n11907_0_0j10
private theorem n11908_0_0j0 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t0
private theorem n11908_0_0j1 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t1
private theorem n11908_0_0j2 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t2
private theorem n11908_0_0j3 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t3
private theorem n11908_0_0j5 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t5
private theorem n11908_0_0j6 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11908_0_0v (fun _ => activeSpan140) n11908_0_0t6
private theorem n11908_0_0j7 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t7
private theorem n11908_0_0j8 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t8
private theorem n11908_0_0j9 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11908_0_0v (by simp) n11908_0_0t9
private theorem n11908_0_0j4 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11908_valid endpointValue11909_valid endpointPass11908_4
private theorem n11908_0_0j10 : SpanFeatureComponent (atomOwner ⟨11908,by decide⟩) 140 (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11908_valid endpointValue11909_valid endpointPass11908_10
theorem atomReplay11908 : Numerics.SpanFeatureBounds (atomOwner ⟨11908,by decide⟩) (atomSpan ⟨11908,by decide⟩) (atomLeft ⟨11908,by decide⟩) (atomRight ⟨11908,by decide⟩) := by
  have hs : atomSpan ⟨11908,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11908,by decide⟩ = (⟨794874899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11908,by decide⟩ = (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11908_0_0j0
  · exact n11908_0_0j1
  · exact n11908_0_0j2
  · exact n11908_0_0j3
  · exact n11908_0_0j4
  · exact n11908_0_0j5
  · exact n11908_0_0j6
  · exact n11908_0_0j7
  · exact n11908_0_0j8
  · exact n11908_0_0j9
  · exact n11908_0_0j10
private theorem n11909_0_0j0 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t0
private theorem n11909_0_0j1 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t1
private theorem n11909_0_0j2 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t2
private theorem n11909_0_0j3 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t3
private theorem n11909_0_0j5 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t5
private theorem n11909_0_0j6 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11909_0_0v (fun _ => activeSpan140) n11909_0_0t6
private theorem n11909_0_0j7 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t7
private theorem n11909_0_0j8 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t8
private theorem n11909_0_0j9 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11909_0_0v (by simp) n11909_0_0t9
private theorem n11909_0_0j4 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11909_valid endpointValue11910_valid endpointPass11909_4
private theorem n11909_0_0j10 : SpanFeatureComponent (atomOwner ⟨11909,by decide⟩) 140 (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) (⟨18400381,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11909_valid endpointValue11910_valid endpointPass11909_10
theorem atomReplay11909 : Numerics.SpanFeatureBounds (atomOwner ⟨11909,by decide⟩) (atomSpan ⟨11909,by decide⟩) (atomLeft ⟨11909,by decide⟩) (atomRight ⟨11909,by decide⟩) := by
  have hs : atomSpan ⟨11909,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11909,by decide⟩ = (⟨31795426981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11909,by decide⟩ = (⟨18400381,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11909_0_0j0
  · exact n11909_0_0j1
  · exact n11909_0_0j2
  · exact n11909_0_0j3
  · exact n11909_0_0j4
  · exact n11909_0_0j5
  · exact n11909_0_0j6
  · exact n11909_0_0j7
  · exact n11909_0_0j8
  · exact n11909_0_0j9
  · exact n11909_0_0j10
private theorem n11910_0_0j0 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t0
private theorem n11910_0_0j1 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t1
private theorem n11910_0_0j2 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t2
private theorem n11910_0_0j3 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t3
private theorem n11910_0_0j5 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t5
private theorem n11910_0_0j6 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11910_0_0v (fun _ => activeSpan140) n11910_0_0t6
private theorem n11910_0_0j7 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t7
private theorem n11910_0_0j8 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t8
private theorem n11910_0_0j9 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11910_0_0v (by simp) n11910_0_0t9
private theorem n11910_0_0j4 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11910_valid endpointValue11911_valid endpointPass11910_4
private theorem n11910_0_0j10 : SpanFeatureComponent (atomOwner ⟨11910,by decide⟩) 140 (⟨18400381,26214400,by decide,by decide⟩ : ℚ) (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11910_valid endpointValue11911_valid endpointPass11910_10
theorem atomReplay11910 : Numerics.SpanFeatureBounds (atomOwner ⟨11910,by decide⟩) (atomSpan ⟨11910,by decide⟩) (atomLeft ⟨11910,by decide⟩) (atomRight ⟨11910,by decide⟩) := by
  have hs : atomSpan ⟨11910,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11910,by decide⟩ = (⟨18400381,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11910,by decide⟩ = (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11910_0_0j0
  · exact n11910_0_0j1
  · exact n11910_0_0j2
  · exact n11910_0_0j3
  · exact n11910_0_0j4
  · exact n11910_0_0j5
  · exact n11910_0_0j6
  · exact n11910_0_0j7
  · exact n11910_0_0j8
  · exact n11910_0_0j9
  · exact n11910_0_0j10
private theorem n11911_0_0j0 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t0
private theorem n11911_0_0j1 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t1
private theorem n11911_0_0j2 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t2
private theorem n11911_0_0j3 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t3
private theorem n11911_0_0j5 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t5
private theorem n11911_0_0j6 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11911_0_0v (fun _ => activeSpan140) n11911_0_0t6
private theorem n11911_0_0j7 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t7
private theorem n11911_0_0j8 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t8
private theorem n11911_0_0j9 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11911_0_0v (by simp) n11911_0_0t9
private theorem n11911_0_0j4 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11911_valid endpointValue11912_valid endpointPass11911_4
private theorem n11911_0_0j10 : SpanFeatureComponent (atomOwner ⟨11911,by decide⟩) 140 (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11911_valid endpointValue11912_valid endpointPass11911_10
theorem atomReplay11911 : Numerics.SpanFeatureBounds (atomOwner ⟨11911,by decide⟩) (atomSpan ⟨11911,by decide⟩) (atomLeft ⟨11911,by decide⟩) (atomRight ⟨11911,by decide⟩) := by
  have hs : atomSpan ⟨11911,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11911,by decide⟩ = (⟨6359258023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11911,by decide⟩ = (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11911_0_0j0
  · exact n11911_0_0j1
  · exact n11911_0_0j2
  · exact n11911_0_0j3
  · exact n11911_0_0j4
  · exact n11911_0_0j5
  · exact n11911_0_0j6
  · exact n11911_0_0j7
  · exact n11911_0_0j8
  · exact n11911_0_0j9
  · exact n11911_0_0j10
private theorem n11912_0_0j0 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t0
private theorem n11912_0_0j1 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t1
private theorem n11912_0_0j2 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t2
private theorem n11912_0_0j3 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t3
private theorem n11912_0_0j5 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t5
private theorem n11912_0_0j6 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11912_0_0v (fun _ => activeSpan140) n11912_0_0t6
private theorem n11912_0_0j7 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t7
private theorem n11912_0_0j8 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t8
private theorem n11912_0_0j9 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11912_0_0v (by simp) n11912_0_0t9
private theorem n11912_0_0j4 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11912_valid endpointValue11913_valid endpointPass11912_4
private theorem n11912_0_0j10 : SpanFeatureComponent (atomOwner ⟨11912,by decide⟩) 140 (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) (⟨235534479,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11912_valid endpointValue11913_valid endpointPass11912_10
theorem atomReplay11912 : Numerics.SpanFeatureBounds (atomOwner ⟨11912,by decide⟩) (atomSpan ⟨11912,by decide⟩) (atomLeft ⟨11912,by decide⟩) (atomRight ⟨11912,by decide⟩) := by
  have hs : atomSpan ⟨11912,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11912,by decide⟩ = (⟨3974590277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11912,by decide⟩ = (⟨235534479,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11912_0_0j0
  · exact n11912_0_0j1
  · exact n11912_0_0j2
  · exact n11912_0_0j3
  · exact n11912_0_0j4
  · exact n11912_0_0j5
  · exact n11912_0_0j6
  · exact n11912_0_0j7
  · exact n11912_0_0j8
  · exact n11912_0_0j9
  · exact n11912_0_0j10
private theorem n11913_0_0j0 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t0
private theorem n11913_0_0j1 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t1
private theorem n11913_0_0j2 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t2
private theorem n11913_0_0j3 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t3
private theorem n11913_0_0j5 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t5
private theorem n11913_0_0j6 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11913_0_0v (fun _ => activeSpan140) n11913_0_0t6
private theorem n11913_0_0j7 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t7
private theorem n11913_0_0j8 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t8
private theorem n11913_0_0j9 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11913_0_0v (by simp) n11913_0_0t9
private theorem n11913_0_0j4 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11913_valid endpointValue11914_valid endpointPass11913_4
private theorem n11913_0_0j10 : SpanFeatureComponent (atomOwner ⟨11913,by decide⟩) 140 (⟨235534479,335544320,by decide,by decide⟩ : ℚ) (⟨62104663,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11913_valid endpointValue11914_valid endpointPass11913_10
theorem atomReplay11913 : Numerics.SpanFeatureBounds (atomOwner ⟨11913,by decide⟩) (atomSpan ⟨11913,by decide⟩) (atomLeft ⟨11913,by decide⟩) (atomRight ⟨11913,by decide⟩) := by
  have hs : atomSpan ⟨11913,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11913,by decide⟩ = (⟨235534479,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11913,by decide⟩ = (⟨62104663,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11913_0_0j0
  · exact n11913_0_0j1
  · exact n11913_0_0j2
  · exact n11913_0_0j3
  · exact n11913_0_0j4
  · exact n11913_0_0j5
  · exact n11913_0_0j6
  · exact n11913_0_0j7
  · exact n11913_0_0j8
  · exact n11913_0_0j9
  · exact n11913_0_0j10
private theorem n11914_0_0j0 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t0
private theorem n11914_0_0j1 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t1
private theorem n11914_0_0j2 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t2
private theorem n11914_0_0j3 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t3
private theorem n11914_0_0j5 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t5
private theorem n11914_0_0j6 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11914_0_0v (fun _ => activeSpan140) n11914_0_0t6
private theorem n11914_0_0j7 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t7
private theorem n11914_0_0j8 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t8
private theorem n11914_0_0j9 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11914_0_0v (by simp) n11914_0_0t9
private theorem n11914_0_0j4 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11914_valid endpointValue11915_valid endpointPass11914_4
private theorem n11914_0_0j10 : SpanFeatureComponent (atomOwner ⟨11914,by decide⟩) 140 (⟨62104663,88473600,by decide,by decide⟩ : ℚ) (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11914_valid endpointValue11915_valid endpointPass11914_10
theorem atomReplay11914 : Numerics.SpanFeatureBounds (atomOwner ⟨11914,by decide⟩) (atomSpan ⟨11914,by decide⟩) (atomLeft ⟨11914,by decide⟩) (atomRight ⟨11914,by decide⟩) := by
  have hs : atomSpan ⟨11914,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11914,by decide⟩ = (⟨62104663,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11914,by decide⟩ = (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11914_0_0j0
  · exact n11914_0_0j1
  · exact n11914_0_0j2
  · exact n11914_0_0j3
  · exact n11914_0_0j4
  · exact n11914_0_0j5
  · exact n11914_0_0j6
  · exact n11914_0_0j7
  · exact n11914_0_0j8
  · exact n11914_0_0j9
  · exact n11914_0_0j10
private theorem n11915_0_0j0 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t0
private theorem n11915_0_0j1 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t1
private theorem n11915_0_0j2 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t2
private theorem n11915_0_0j3 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t3
private theorem n11915_0_0j5 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t5
private theorem n11915_0_0j6 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11915_0_0v (fun _ => activeSpan140) n11915_0_0t6
private theorem n11915_0_0j7 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t7
private theorem n11915_0_0j8 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t8
private theorem n11915_0_0j9 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11915_0_0v (by simp) n11915_0_0t9
private theorem n11915_0_0j4 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11915_valid endpointValue11916_valid endpointPass11915_4
private theorem n11915_0_0j10 : SpanFeatureComponent (atomOwner ⟨11915,by decide⟩) 140 (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) (⟨29443013,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11915_valid endpointValue11916_valid endpointPass11915_10
theorem atomReplay11915 : Numerics.SpanFeatureBounds (atomOwner ⟨11915,by decide⟩) (atomSpan ⟨11915,by decide⟩) (atomLeft ⟨11915,by decide⟩) (atomRight ⟨11915,by decide⟩) := by
  have hs : atomSpan ⟨11915,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11915,by decide⟩ = (⟨31798020583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11915,by decide⟩ = (⟨29443013,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11915_0_0j0
  · exact n11915_0_0j1
  · exact n11915_0_0j2
  · exact n11915_0_0j3
  · exact n11915_0_0j4
  · exact n11915_0_0j5
  · exact n11915_0_0j6
  · exact n11915_0_0j7
  · exact n11915_0_0j8
  · exact n11915_0_0j9
  · exact n11915_0_0j10
private theorem n11916_0_0j0 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t0
private theorem n11916_0_0j1 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t1
private theorem n11916_0_0j2 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t2
private theorem n11916_0_0j3 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t3
private theorem n11916_0_0j5 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t5
private theorem n11916_0_0j6 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11916_0_0v (fun _ => activeSpan140) n11916_0_0t6
private theorem n11916_0_0j7 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t7
private theorem n11916_0_0j8 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t8
private theorem n11916_0_0j9 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11916_0_0v (by simp) n11916_0_0t9
private theorem n11916_0_0j4 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11916_valid endpointValue11917_valid endpointPass11916_4
private theorem n11916_0_0j10 : SpanFeatureComponent (atomOwner ⟨11916,by decide⟩) 140 (⟨29443013,41943040,by decide,by decide⟩ : ℚ) (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11916_valid endpointValue11917_valid endpointPass11916_10
theorem atomReplay11916 : Numerics.SpanFeatureBounds (atomOwner ⟨11916,by decide⟩) (atomSpan ⟨11916,by decide⟩) (atomLeft ⟨11916,by decide⟩) (atomRight ⟨11916,by decide⟩) := by
  have hs : atomSpan ⟨11916,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11916,by decide⟩ = (⟨29443013,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11916,by decide⟩ = (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11916_0_0j0
  · exact n11916_0_0j1
  · exact n11916_0_0j2
  · exact n11916_0_0j3
  · exact n11916_0_0j4
  · exact n11916_0_0j5
  · exact n11916_0_0j6
  · exact n11916_0_0j7
  · exact n11916_0_0j8
  · exact n11916_0_0j9
  · exact n11916_0_0j10
private theorem n11917_0_0j0 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t0
private theorem n11917_0_0j1 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t1
private theorem n11917_0_0j2 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t2
private theorem n11917_0_0j3 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t3
private theorem n11917_0_0j5 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t5
private theorem n11917_0_0j6 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11917_0_0v (fun _ => activeSpan140) n11917_0_0t6
private theorem n11917_0_0j7 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t7
private theorem n11917_0_0j8 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t8
private theorem n11917_0_0j9 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11917_0_0v (by simp) n11917_0_0t9
private theorem n11917_0_0j4 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11917_valid endpointValue11918_valid endpointPass11917_4
private theorem n11917_0_0j10 : SpanFeatureComponent (atomOwner ⟨11917,by decide⟩) 140 (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) (⟨99372881,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11917_valid endpointValue11918_valid endpointPass11917_10
theorem atomReplay11917 : Numerics.SpanFeatureBounds (atomOwner ⟨11917,by decide⟩) (atomSpan ⟨11917,by decide⟩) (atomLeft ⟨11917,by decide⟩) (atomRight ⟨11917,by decide⟩) := by
  have hs : atomSpan ⟨11917,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11917,by decide⟩ = (⟨31798887821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11917,by decide⟩ = (⟨99372881,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11917_0_0j0
  · exact n11917_0_0j1
  · exact n11917_0_0j2
  · exact n11917_0_0j3
  · exact n11917_0_0j4
  · exact n11917_0_0j5
  · exact n11917_0_0j6
  · exact n11917_0_0j7
  · exact n11917_0_0j8
  · exact n11917_0_0j9
  · exact n11917_0_0j10
private theorem n11918_0_0j0 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t0
private theorem n11918_0_0j1 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t1
private theorem n11918_0_0j2 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t2
private theorem n11918_0_0j3 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t3
private theorem n11918_0_0j5 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t5
private theorem n11918_0_0j6 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11918_0_0v (fun _ => activeSpan140) n11918_0_0t6
private theorem n11918_0_0j7 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t7
private theorem n11918_0_0j8 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t8
private theorem n11918_0_0j9 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11918_0_0v (by simp) n11918_0_0t9
private theorem n11918_0_0j4 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11918_valid endpointValue11919_valid endpointPass11918_4
private theorem n11918_0_0j10 : SpanFeatureComponent (atomOwner ⟨11918,by decide⟩) 140 (⟨99372881,141557760,by decide,by decide⟩ : ℚ) (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11918_valid endpointValue11919_valid endpointPass11918_10
theorem atomReplay11918 : Numerics.SpanFeatureBounds (atomOwner ⟨11918,by decide⟩) (atomSpan ⟨11918,by decide⟩) (atomLeft ⟨11918,by decide⟩) (atomRight ⟨11918,by decide⟩) := by
  have hs : atomSpan ⟨11918,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11918,by decide⟩ = (⟨99372881,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11918,by decide⟩ = (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11918_0_0j0
  · exact n11918_0_0j1
  · exact n11918_0_0j2
  · exact n11918_0_0j3
  · exact n11918_0_0j4
  · exact n11918_0_0j5
  · exact n11918_0_0j6
  · exact n11918_0_0j7
  · exact n11918_0_0j8
  · exact n11918_0_0j9
  · exact n11918_0_0j10
private theorem n11919_0_0j0 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t0
private theorem n11919_0_0j1 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t1
private theorem n11919_0_0j2 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t2
private theorem n11919_0_0j3 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t3
private theorem n11919_0_0j5 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t5
private theorem n11919_0_0j6 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11919_0_0v (fun _ => activeSpan140) n11919_0_0t6
private theorem n11919_0_0j7 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t7
private theorem n11919_0_0j8 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t8
private theorem n11919_0_0j9 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11919_0_0v (by simp) n11919_0_0t9
private theorem n11919_0_0j4 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11919_valid endpointValue11920_valid endpointPass11919_4
private theorem n11919_0_0j10 : SpanFeatureComponent (atomOwner ⟨11919,by decide⟩) 140 (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11919_valid endpointValue11920_valid endpointPass11919_10
theorem atomReplay11919 : Numerics.SpanFeatureBounds (atomOwner ⟨11919,by decide⟩) (atomSpan ⟨11919,by decide⟩) (atomLeft ⟨11919,by decide⟩) (atomRight ⟨11919,by decide⟩) := by
  have hs : atomSpan ⟨11919,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11919,by decide⟩ = (⟨1177768753,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11919,by decide⟩ = (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11919_0_0j0
  · exact n11919_0_0j1
  · exact n11919_0_0j2
  · exact n11919_0_0j3
  · exact n11919_0_0j4
  · exact n11919_0_0j5
  · exact n11919_0_0j6
  · exact n11919_0_0j7
  · exact n11919_0_0j8
  · exact n11919_0_0j9
  · exact n11919_0_0j10
private theorem n11920_0_0j0 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t0
private theorem n11920_0_0j1 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t1
private theorem n11920_0_0j2 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t2
private theorem n11920_0_0j3 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t3
private theorem n11920_0_0j5 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t5
private theorem n11920_0_0j6 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11920_0_0v (fun _ => activeSpan140) n11920_0_0t6
private theorem n11920_0_0j7 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t7
private theorem n11920_0_0j8 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t8
private theorem n11920_0_0j9 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11920_0_0v (by simp) n11920_0_0t9
private theorem n11920_0_0j4 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11920_valid endpointValue11921_valid endpointPass11920_4
private theorem n11920_0_0j10 : SpanFeatureComponent (atomOwner ⟨11920,by decide⟩) 140 (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11920_valid endpointValue11921_valid endpointPass11920_10
theorem atomReplay11920 : Numerics.SpanFeatureBounds (atomOwner ⟨11920,by decide⟩) (atomSpan ⟨11920,by decide⟩) (atomLeft ⟨11920,by decide⟩) (atomRight ⟨11920,by decide⟩) := by
  have hs : atomSpan ⟨11920,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11920,by decide⟩ = (⟨3975023881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11920,by decide⟩ = (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11920_0_0j0
  · exact n11920_0_0j1
  · exact n11920_0_0j2
  · exact n11920_0_0j3
  · exact n11920_0_0j4
  · exact n11920_0_0j5
  · exact n11920_0_0j6
  · exact n11920_0_0j7
  · exact n11920_0_0j8
  · exact n11920_0_0j9
  · exact n11920_0_0j10
private theorem n11921_0_0j0 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t0
private theorem n11921_0_0j1 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t1
private theorem n11921_0_0j2 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t2
private theorem n11921_0_0j3 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t3
private theorem n11921_0_0j5 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t5
private theorem n11921_0_0j6 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11921_0_0v (fun _ => activeSpan140) n11921_0_0t6
private theorem n11921_0_0j7 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t7
private theorem n11921_0_0j8 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t8
private theorem n11921_0_0j9 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11921_0_0v (by simp) n11921_0_0t9
private theorem n11921_0_0j4 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11921_valid endpointValue11922_valid endpointPass11921_4
private theorem n11921_0_0j10 : SpanFeatureComponent (atomOwner ⟨11921,by decide⟩) 140 (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) (⟨287553,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11921_valid endpointValue11922_valid endpointPass11921_10
theorem atomReplay11921 : Numerics.SpanFeatureBounds (atomOwner ⟨11921,by decide⟩) (atomSpan ⟨11921,by decide⟩) (atomLeft ⟨11921,by decide⟩) (atomRight ⟨11921,by decide⟩) := by
  have hs : atomSpan ⟨11921,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11921,by decide⟩ = (⟨6360125213,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11921,by decide⟩ = (⟨287553,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11921_0_0j0
  · exact n11921_0_0j1
  · exact n11921_0_0j2
  · exact n11921_0_0j3
  · exact n11921_0_0j4
  · exact n11921_0_0j5
  · exact n11921_0_0j6
  · exact n11921_0_0j7
  · exact n11921_0_0j8
  · exact n11921_0_0j9
  · exact n11921_0_0j10
private theorem n11922_0_0j0 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t0
private theorem n11922_0_0j1 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t1
private theorem n11922_0_0j2 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t2
private theorem n11922_0_0j3 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t3
private theorem n11922_0_0j5 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t5
private theorem n11922_0_0j6 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11922_0_0v (fun _ => activeSpan140) n11922_0_0t6
private theorem n11922_0_0j7 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t7
private theorem n11922_0_0j8 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t8
private theorem n11922_0_0j9 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11922_0_0v (by simp) n11922_0_0t9
private theorem n11922_0_0j4 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11922_valid endpointValue11923_valid endpointPass11922_4
private theorem n11922_0_0j10 : SpanFeatureComponent (atomOwner ⟨11922,by decide⟩) 140 (⟨287553,409600,by decide,by decide⟩ : ℚ) (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11922_valid endpointValue11923_valid endpointPass11922_10
theorem atomReplay11922 : Numerics.SpanFeatureBounds (atomOwner ⟨11922,by decide⟩) (atomSpan ⟨11922,by decide⟩) (atomLeft ⟨11922,by decide⟩) (atomRight ⟨11922,by decide⟩) := by
  have hs : atomSpan ⟨11922,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11922,by decide⟩ = (⟨287553,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11922,by decide⟩ = (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11922_0_0j0
  · exact n11922_0_0j1
  · exact n11922_0_0j2
  · exact n11922_0_0j3
  · exact n11922_0_0j4
  · exact n11922_0_0j5
  · exact n11922_0_0j6
  · exact n11922_0_0j7
  · exact n11922_0_0j8
  · exact n11922_0_0j9
  · exact n11922_0_0j10
private theorem n11923_0_0j0 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t0
private theorem n11923_0_0j1 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t1
private theorem n11923_0_0j2 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t2
private theorem n11923_0_0j3 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t3
private theorem n11923_0_0j5 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t5
private theorem n11923_0_0j6 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11923_0_0v (fun _ => activeSpan140) n11923_0_0t6
private theorem n11923_0_0j7 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t7
private theorem n11923_0_0j8 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t8
private theorem n11923_0_0j9 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11923_0_0v (by simp) n11923_0_0t9
private theorem n11923_0_0j4 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11923_valid endpointValue11924_valid endpointPass11923_4
private theorem n11923_0_0j10 : SpanFeatureComponent (atomOwner ⟨11923,by decide⟩) 140 (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11923_valid endpointValue11924_valid endpointPass11923_10
theorem atomReplay11923 : Numerics.SpanFeatureBounds (atomOwner ⟨11923,by decide⟩) (atomSpan ⟨11923,by decide⟩) (atomLeft ⟨11923,by decide⟩) (atomRight ⟨11923,by decide⟩) := by
  have hs : atomSpan ⟨11923,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11923,by decide⟩ = (⟨1272059879,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11923,by decide⟩ = (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11923_0_0j0
  · exact n11923_0_0j1
  · exact n11923_0_0j2
  · exact n11923_0_0j3
  · exact n11923_0_0j4
  · exact n11923_0_0j5
  · exact n11923_0_0j6
  · exact n11923_0_0j7
  · exact n11923_0_0j8
  · exact n11923_0_0j9
  · exact n11923_0_0j10
private theorem n11924_0_0j0 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t0
private theorem n11924_0_0j1 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t1
private theorem n11924_0_0j2 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t2
private theorem n11924_0_0j3 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t3
private theorem n11924_0_0j5 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t5
private theorem n11924_0_0j6 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11924_0_0v (fun _ => activeSpan140) n11924_0_0t6
private theorem n11924_0_0j7 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t7
private theorem n11924_0_0j8 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t8
private theorem n11924_0_0j9 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11924_0_0v (by simp) n11924_0_0t9
private theorem n11924_0_0j4 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11924_valid endpointValue11925_valid endpointPass11924_4
private theorem n11924_0_0j10 : SpanFeatureComponent (atomOwner ⟨11924,by decide⟩) 140 (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11924_valid endpointValue11925_valid endpointPass11924_10
theorem atomReplay11924 : Numerics.SpanFeatureBounds (atomOwner ⟨11924,by decide⟩) (atomSpan ⟨11924,by decide⟩) (atomLeft ⟨11924,by decide⟩) (atomRight ⟨11924,by decide⟩) := by
  have hs : atomSpan ⟨11924,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11924,by decide⟩ = (⟨3975241607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11924,by decide⟩ = (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11924_0_0j0
  · exact n11924_0_0j1
  · exact n11924_0_0j2
  · exact n11924_0_0j3
  · exact n11924_0_0j4
  · exact n11924_0_0j5
  · exact n11924_0_0j6
  · exact n11924_0_0j7
  · exact n11924_0_0j8
  · exact n11924_0_0j9
  · exact n11924_0_0j10
private theorem n11925_0_0j0 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t0
private theorem n11925_0_0j1 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t1
private theorem n11925_0_0j2 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t2
private theorem n11925_0_0j3 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t3
private theorem n11925_0_0j5 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t5
private theorem n11925_0_0j6 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11925_0_0v (fun _ => activeSpan140) n11925_0_0t6
private theorem n11925_0_0j7 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t7
private theorem n11925_0_0j8 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t8
private theorem n11925_0_0j9 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11925_0_0v (by simp) n11925_0_0t9
private theorem n11925_0_0j4 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11925_valid endpointValue11926_valid endpointPass11925_4
private theorem n11925_0_0j10 : SpanFeatureComponent (atomOwner ⟨11925,by decide⟩) 140 (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) (⟨99383767,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11925_valid endpointValue11926_valid endpointPass11925_10
theorem atomReplay11925 : Numerics.SpanFeatureBounds (atomOwner ⟨11925,by decide⟩) (atomSpan ⟨11925,by decide⟩) (atomLeft ⟨11925,by decide⟩) (atomRight ⟨11925,by decide⟩) := by
  have hs : atomSpan ⟨11925,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11925,by decide⟩ = (⟨1177865519,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11925,by decide⟩ = (⟨99383767,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11925_0_0j0
  · exact n11925_0_0j1
  · exact n11925_0_0j2
  · exact n11925_0_0j3
  · exact n11925_0_0j4
  · exact n11925_0_0j5
  · exact n11925_0_0j6
  · exact n11925_0_0j7
  · exact n11925_0_0j8
  · exact n11925_0_0j9
  · exact n11925_0_0j10
private theorem n11926_0_0j0 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t0
private theorem n11926_0_0j1 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t1
private theorem n11926_0_0j2 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t2
private theorem n11926_0_0j3 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t3
private theorem n11926_0_0j5 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t5
private theorem n11926_0_0j6 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11926_0_0v (fun _ => activeSpan140) n11926_0_0t6
private theorem n11926_0_0j7 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t7
private theorem n11926_0_0j8 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t8
private theorem n11926_0_0j9 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11926_0_0v (by simp) n11926_0_0t9
private theorem n11926_0_0j4 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11926_valid endpointValue11927_valid endpointPass11926_4
private theorem n11926_0_0j10 : SpanFeatureComponent (atomOwner ⟨11926,by decide⟩) 140 (⟨99383767,141557760,by decide,by decide⟩ : ℚ) (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11926_valid endpointValue11927_valid endpointPass11926_10
theorem atomReplay11926 : Numerics.SpanFeatureBounds (atomOwner ⟨11926,by decide⟩) (atomSpan ⟨11926,by decide⟩) (atomLeft ⟨11926,by decide⟩) (atomRight ⟨11926,by decide⟩) := by
  have hs : atomSpan ⟨11926,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11926,by decide⟩ = (⟨99383767,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11926,by decide⟩ = (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11926_0_0j0
  · exact n11926_0_0j1
  · exact n11926_0_0j2
  · exact n11926_0_0j3
  · exact n11926_0_0j4
  · exact n11926_0_0j5
  · exact n11926_0_0j6
  · exact n11926_0_0j7
  · exact n11926_0_0j8
  · exact n11926_0_0j9
  · exact n11926_0_0j10
private theorem n11927_0_0j0 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t0
private theorem n11927_0_0j1 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t1
private theorem n11927_0_0j2 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t2
private theorem n11927_0_0j3 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t3
private theorem n11927_0_0j5 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t5
private theorem n11927_0_0j6 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11927_0_0v (fun _ => activeSpan140) n11927_0_0t6
private theorem n11927_0_0j7 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t7
private theorem n11927_0_0j8 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t8
private theorem n11927_0_0j9 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11927_0_0v (by simp) n11927_0_0t9
private theorem n11927_0_0j4 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11927_valid endpointValue11928_valid endpointPass11927_4
private theorem n11927_0_0j10 : SpanFeatureComponent (atomOwner ⟨11927,by decide⟩) 140 (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) (⟨29447851,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11927_valid endpointValue11928_valid endpointPass11927_10
theorem atomReplay11927 : Numerics.SpanFeatureBounds (atomOwner ⟨11927,by decide⟩) (atomSpan ⟨11927,by decide⟩) (atomLeft ⟨11927,by decide⟩) (atomRight ⟨11927,by decide⟩) := by
  have hs : atomSpan ⟨11927,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11927,by decide⟩ = (⟨31803242131,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11927,by decide⟩ = (⟨29447851,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11927_0_0j0
  · exact n11927_0_0j1
  · exact n11927_0_0j2
  · exact n11927_0_0j3
  · exact n11927_0_0j4
  · exact n11927_0_0j5
  · exact n11927_0_0j6
  · exact n11927_0_0j7
  · exact n11927_0_0j8
  · exact n11927_0_0j9
  · exact n11927_0_0j10
private theorem n11928_0_0j0 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t0
private theorem n11928_0_0j1 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t1
private theorem n11928_0_0j2 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t2
private theorem n11928_0_0j3 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t3
private theorem n11928_0_0j5 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t5
private theorem n11928_0_0j6 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11928_0_0v (fun _ => activeSpan140) n11928_0_0t6
private theorem n11928_0_0j7 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t7
private theorem n11928_0_0j8 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t8
private theorem n11928_0_0j9 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11928_0_0v (by simp) n11928_0_0t9
private theorem n11928_0_0j4 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11928_valid endpointValue11929_valid endpointPass11928_4
private theorem n11928_0_0j10 : SpanFeatureComponent (atomOwner ⟨11928,by decide⟩) 140 (⟨29447851,41943040,by decide,by decide⟩ : ℚ) (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11928_valid endpointValue11929_valid endpointPass11928_10
theorem atomReplay11928 : Numerics.SpanFeatureBounds (atomOwner ⟨11928,by decide⟩) (atomSpan ⟨11928,by decide⟩) (atomLeft ⟨11928,by decide⟩) (atomRight ⟨11928,by decide⟩) := by
  have hs : atomSpan ⟨11928,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11928,by decide⟩ = (⟨29447851,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11928,by decide⟩ = (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11928_0_0j0
  · exact n11928_0_0j1
  · exact n11928_0_0j2
  · exact n11928_0_0j3
  · exact n11928_0_0j4
  · exact n11928_0_0j5
  · exact n11928_0_0j6
  · exact n11928_0_0j7
  · exact n11928_0_0j8
  · exact n11928_0_0j9
  · exact n11928_0_0j10
private theorem n11929_0_0j0 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t0
private theorem n11929_0_0j1 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t1
private theorem n11929_0_0j2 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t2
private theorem n11929_0_0j3 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t3
private theorem n11929_0_0j5 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t5
private theorem n11929_0_0j6 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11929_0_0v (fun _ => activeSpan140) n11929_0_0t6
private theorem n11929_0_0j7 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t7
private theorem n11929_0_0j8 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t8
private theorem n11929_0_0j9 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11929_0_0v (by simp) n11929_0_0t9
private theorem n11929_0_0j4 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11929_valid endpointValue11930_valid endpointPass11929_4
private theorem n11929_0_0j10 : SpanFeatureComponent (atomOwner ⟨11929,by decide⟩) 140 (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) (⟨62118269,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11929_valid endpointValue11930_valid endpointPass11929_10
theorem atomReplay11929 : Numerics.SpanFeatureBounds (atomOwner ⟨11929,by decide⟩) (atomSpan ⟨11929,by decide⟩) (atomLeft ⟨11929,by decide⟩) (atomRight ⟨11929,by decide⟩) := by
  have hs : atomSpan ⟨11929,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11929,by decide⟩ = (⟨31804116281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11929,by decide⟩ = (⟨62118269,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11929_0_0j0
  · exact n11929_0_0j1
  · exact n11929_0_0j2
  · exact n11929_0_0j3
  · exact n11929_0_0j4
  · exact n11929_0_0j5
  · exact n11929_0_0j6
  · exact n11929_0_0j7
  · exact n11929_0_0j8
  · exact n11929_0_0j9
  · exact n11929_0_0j10
private theorem n11930_0_0j0 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t0
private theorem n11930_0_0j1 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t1
private theorem n11930_0_0j2 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t2
private theorem n11930_0_0j3 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t3
private theorem n11930_0_0j5 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t5
private theorem n11930_0_0j6 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11930_0_0v (fun _ => activeSpan140) n11930_0_0t6
private theorem n11930_0_0j7 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t7
private theorem n11930_0_0j8 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t8
private theorem n11930_0_0j9 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11930_0_0v (by simp) n11930_0_0t9
private theorem n11930_0_0j4 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11930_valid endpointValue11931_valid endpointPass11930_4
private theorem n11930_0_0j10 : SpanFeatureComponent (atomOwner ⟨11930,by decide⟩) 140 (⟨62118269,88473600,by decide,by decide⟩ : ℚ) (⟨235592529,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11930_valid endpointValue11931_valid endpointPass11930_10
theorem atomReplay11930 : Numerics.SpanFeatureBounds (atomOwner ⟨11930,by decide⟩) (atomSpan ⟨11930,by decide⟩) (atomLeft ⟨11930,by decide⟩) (atomRight ⟨11930,by decide⟩) := by
  have hs : atomSpan ⟨11930,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11930,by decide⟩ = (⟨62118269,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11930,by decide⟩ = (⟨235592529,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11930_0_0j0
  · exact n11930_0_0j1
  · exact n11930_0_0j2
  · exact n11930_0_0j3
  · exact n11930_0_0j4
  · exact n11930_0_0j5
  · exact n11930_0_0j6
  · exact n11930_0_0j7
  · exact n11930_0_0j8
  · exact n11930_0_0j9
  · exact n11930_0_0j10
private theorem n11931_0_0j0 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t0
private theorem n11931_0_0j1 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t1
private theorem n11931_0_0j2 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t2
private theorem n11931_0_0j3 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t3
private theorem n11931_0_0j5 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t5
private theorem n11931_0_0j6 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11931_0_0v (fun _ => activeSpan140) n11931_0_0t6
private theorem n11931_0_0j7 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t7
private theorem n11931_0_0j8 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t8
private theorem n11931_0_0j9 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11931_0_0v (by simp) n11931_0_0t9
private theorem n11931_0_0j4 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11931_valid endpointValue11932_valid endpointPass11931_4
private theorem n11931_0_0j10 : SpanFeatureComponent (atomOwner ⟨11931,by decide⟩) 140 (⟨235592529,335544320,by decide,by decide⟩ : ℚ) (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11931_valid endpointValue11932_valid endpointPass11931_10
theorem atomReplay11931 : Numerics.SpanFeatureBounds (atomOwner ⟨11931,by decide⟩) (atomSpan ⟨11931,by decide⟩) (atomLeft ⟨11931,by decide⟩) (atomRight ⟨11931,by decide⟩) := by
  have hs : atomSpan ⟨11931,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11931,by decide⟩ = (⟨235592529,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11931,by decide⟩ = (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11931_0_0j0
  · exact n11931_0_0j1
  · exact n11931_0_0j2
  · exact n11931_0_0j3
  · exact n11931_0_0j4
  · exact n11931_0_0j5
  · exact n11931_0_0j6
  · exact n11931_0_0j7
  · exact n11931_0_0j8
  · exact n11931_0_0j9
  · exact n11931_0_0j10
private theorem n11932_0_0j0 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t0
private theorem n11932_0_0j1 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t1
private theorem n11932_0_0j2 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t2
private theorem n11932_0_0j3 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t3
private theorem n11932_0_0j5 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t5
private theorem n11932_0_0j6 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11932_0_0v (fun _ => activeSpan140) n11932_0_0t6
private theorem n11932_0_0j7 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t7
private theorem n11932_0_0j8 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t8
private theorem n11932_0_0j9 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11932_0_0v (by simp) n11932_0_0t9
private theorem n11932_0_0j4 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11932_valid endpointValue11933_valid endpointPass11932_4
private theorem n11932_0_0j10 : SpanFeatureComponent (atomOwner ⟨11932,by decide⟩) 140 (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11932_valid endpointValue11933_valid endpointPass11932_10
theorem atomReplay11932 : Numerics.SpanFeatureBounds (atomOwner ⟨11932,by decide⟩) (atomSpan ⟨11932,by decide⟩) (atomLeft ⟨11932,by decide⟩) (atomRight ⟨11932,by decide⟩) := by
  have hs : atomSpan ⟨11932,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11932,by decide⟩ = (⟨3975678667,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11932,by decide⟩ = (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11932_0_0j0
  · exact n11932_0_0j1
  · exact n11932_0_0j2
  · exact n11932_0_0j3
  · exact n11932_0_0j4
  · exact n11932_0_0j5
  · exact n11932_0_0j6
  · exact n11932_0_0j7
  · exact n11932_0_0j8
  · exact n11932_0_0j9
  · exact n11932_0_0j10
private theorem n11933_0_0j0 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t0
private theorem n11933_0_0j1 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t1
private theorem n11933_0_0j2 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t2
private theorem n11933_0_0j3 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t3
private theorem n11933_0_0j5 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t5
private theorem n11933_0_0j6 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11933_0_0v (fun _ => activeSpan140) n11933_0_0t6
private theorem n11933_0_0j7 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t7
private theorem n11933_0_0j8 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t8
private theorem n11933_0_0j9 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11933_0_0v (by simp) n11933_0_0t9
private theorem n11933_0_0j4 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11933_valid endpointValue11934_valid endpointPass11933_4
private theorem n11933_0_0j10 : SpanFeatureComponent (atomOwner ⟨11933,by decide⟩) 140 (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) (⟨18406427,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11933_valid endpointValue11934_valid endpointPass11933_10
theorem atomReplay11933 : Numerics.SpanFeatureBounds (atomOwner ⟨11933,by decide⟩) (atomSpan ⟨11933,by decide⟩) (atomLeft ⟨11933,by decide⟩) (atomRight ⟨11933,by decide⟩) := by
  have hs : atomSpan ⟨11933,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11933,by decide⟩ = (⟨6361173497,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11933,by decide⟩ = (⟨18406427,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11933_0_0j0
  · exact n11933_0_0j1
  · exact n11933_0_0j2
  · exact n11933_0_0j3
  · exact n11933_0_0j4
  · exact n11933_0_0j5
  · exact n11933_0_0j6
  · exact n11933_0_0j7
  · exact n11933_0_0j8
  · exact n11933_0_0j9
  · exact n11933_0_0j10
private theorem n11934_0_0j0 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t0
private theorem n11934_0_0j1 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t1
private theorem n11934_0_0j2 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t2
private theorem n11934_0_0j3 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t3
private theorem n11934_0_0j5 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t5
private theorem n11934_0_0j6 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11934_0_0v (fun _ => activeSpan140) n11934_0_0t6
private theorem n11934_0_0j7 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t7
private theorem n11934_0_0j8 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t8
private theorem n11934_0_0j9 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11934_0_0v (by simp) n11934_0_0t9
private theorem n11934_0_0j4 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11934_valid endpointValue11935_valid endpointPass11934_4
private theorem n11934_0_0j10 : SpanFeatureComponent (atomOwner ⟨11934,by decide⟩) 140 (⟨18406427,26214400,by decide,by decide⟩ : ℚ) (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11934_valid endpointValue11935_valid endpointPass11934_10
theorem atomReplay11934 : Numerics.SpanFeatureBounds (atomOwner ⟨11934,by decide⟩) (atomSpan ⟨11934,by decide⟩) (atomLeft ⟨11934,by decide⟩) (atomRight ⟨11934,by decide⟩) := by
  have hs : atomSpan ⟨11934,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11934,by decide⟩ = (⟨18406427,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11934,by decide⟩ = (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11934_0_0j0
  · exact n11934_0_0j1
  · exact n11934_0_0j2
  · exact n11934_0_0j3
  · exact n11934_0_0j4
  · exact n11934_0_0j5
  · exact n11934_0_0j6
  · exact n11934_0_0j7
  · exact n11934_0_0j8
  · exact n11934_0_0j9
  · exact n11934_0_0j10
private theorem n11935_0_0j0 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t0
private theorem n11935_0_0j1 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t1
private theorem n11935_0_0j2 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t2
private theorem n11935_0_0j3 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t3
private theorem n11935_0_0j5 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t5
private theorem n11935_0_0j6 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11935_0_0v (fun _ => activeSpan140) n11935_0_0t6
private theorem n11935_0_0j7 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t7
private theorem n11935_0_0j8 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t8
private theorem n11935_0_0j9 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11935_0_0v (by simp) n11935_0_0t9
private theorem n11935_0_0j4 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11935_valid endpointValue11936_valid endpointPass11935_4
private theorem n11935_0_0j10 : SpanFeatureComponent (atomOwner ⟨11935,by decide⟩) 140 (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11935_valid endpointValue11936_valid endpointPass11935_10
theorem atomReplay11935 : Numerics.SpanFeatureBounds (atomOwner ⟨11935,by decide⟩) (atomSpan ⟨11935,by decide⟩) (atomLeft ⟨11935,by decide⟩) (atomRight ⟨11935,by decide⟩) := by
  have hs : atomSpan ⟨11935,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11935,by decide⟩ = (⟨31806744443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11935,by decide⟩ = (⟨795179581,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11935_0_0j0
  · exact n11935_0_0j1
  · exact n11935_0_0j2
  · exact n11935_0_0j3
  · exact n11935_0_0j4
  · exact n11935_0_0j5
  · exact n11935_0_0j6
  · exact n11935_0_0j7
  · exact n11935_0_0j8
  · exact n11935_0_0j9
  · exact n11935_0_0j10

theorem replayPart372 : CoversIndices AtomReplayed 11904 11936 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11904 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11904
  · intro h
    exact atomReplay11905
  · intro h
    exact atomReplay11906
  · intro h
    exact atomReplay11907
  · intro h
    exact atomReplay11908
  · intro h
    exact atomReplay11909
  · intro h
    exact atomReplay11910
  · intro h
    exact atomReplay11911
  · intro h
    exact atomReplay11912
  · intro h
    exact atomReplay11913
  · intro h
    exact atomReplay11914
  · intro h
    exact atomReplay11915
  · intro h
    exact atomReplay11916
  · intro h
    exact atomReplay11917
  · intro h
    exact atomReplay11918
  · intro h
    exact atomReplay11919
  · intro h
    exact atomReplay11920
  · intro h
    exact atomReplay11921
  · intro h
    exact atomReplay11922
  · intro h
    exact atomReplay11923
  · intro h
    exact atomReplay11924
  · intro h
    exact atomReplay11925
  · intro h
    exact atomReplay11926
  · intro h
    exact atomReplay11927
  · intro h
    exact atomReplay11928
  · intro h
    exact atomReplay11929
  · intro h
    exact atomReplay11930
  · intro h
    exact atomReplay11931
  · intro h
    exact atomReplay11932
  · intro h
    exact atomReplay11933
  · intro h
    exact atomReplay11934
  · intro h
    exact atomReplay11935
end Frankl.CertificateFeature
