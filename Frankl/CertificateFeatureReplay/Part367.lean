import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part367
import Frankl.CertificateFeatureReplay.Part365
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11744_0_0j0 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t0
private theorem n11744_0_0j1 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t1
private theorem n11744_0_0j2 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t2
private theorem n11744_0_0j3 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t3
private theorem n11744_0_0j5 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t5
private theorem n11744_0_0j6 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11744_0_0v (fun _ => activeSpan140) n11744_0_0t6
private theorem n11744_0_0j7 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t7
private theorem n11744_0_0j8 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t8
private theorem n11744_0_0j9 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11744_0_0v (by simp) n11744_0_0t9
private theorem n11744_0_0j4 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11744_valid endpointValue11745_valid endpointPass11744_4
private theorem n11744_0_0j10 : SpanFeatureComponent (atomOwner ⟨11744,by decide⟩) 140 (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11744_valid endpointValue11745_valid endpointPass11744_10
theorem atomReplay11744 : Numerics.SpanFeatureBounds (atomOwner ⟨11744,by decide⟩) (atomSpan ⟨11744,by decide⟩) (atomLeft ⟨11744,by decide⟩) (atomRight ⟨11744,by decide⟩) := by
  have hs : atomSpan ⟨11744,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11744,by decide⟩ = (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11744,by decide⟩ = (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11744_0_0j0
  · exact n11744_0_0j1
  · exact n11744_0_0j2
  · exact n11744_0_0j3
  · exact n11744_0_0j4
  · exact n11744_0_0j5
  · exact n11744_0_0j6
  · exact n11744_0_0j7
  · exact n11744_0_0j8
  · exact n11744_0_0j9
  · exact n11744_0_0j10
private theorem n11745_0_0j0 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t0
private theorem n11745_0_0j1 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t1
private theorem n11745_0_0j2 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t2
private theorem n11745_0_0j3 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t3
private theorem n11745_0_0j5 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t5
private theorem n11745_0_0j6 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11745_0_0v (fun _ => activeSpan140) n11745_0_0t6
private theorem n11745_0_0j7 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t7
private theorem n11745_0_0j8 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t8
private theorem n11745_0_0j9 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11745_0_0v (by simp) n11745_0_0t9
private theorem n11745_0_0j4 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11745_valid endpointValue11746_valid endpointPass11745_4
private theorem n11745_0_0j10 : SpanFeatureComponent (atomOwner ⟨11745,by decide⟩) 140 (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) (⟨193691,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11745_valid endpointValue11746_valid endpointPass11745_10
theorem atomReplay11745 : Numerics.SpanFeatureBounds (atomOwner ⟨11745,by decide⟩) (atomSpan ⟨11745,by decide⟩) (atomLeft ⟨11745,by decide⟩) (atomRight ⟨11745,by decide⟩) := by
  have hs : atomSpan ⟨11745,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11745,by decide⟩ = (⟨1175334899,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11745,by decide⟩ = (⟨193691,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11745_0_0j0
  · exact n11745_0_0j1
  · exact n11745_0_0j2
  · exact n11745_0_0j3
  · exact n11745_0_0j4
  · exact n11745_0_0j5
  · exact n11745_0_0j6
  · exact n11745_0_0j7
  · exact n11745_0_0j8
  · exact n11745_0_0j9
  · exact n11745_0_0j10
private theorem n11746_0_0j0 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t0
private theorem n11746_0_0j1 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t1
private theorem n11746_0_0j2 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t2
private theorem n11746_0_0j3 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t3
private theorem n11746_0_0j5 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t5
private theorem n11746_0_0j6 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11746_0_0v (fun _ => activeSpan140) n11746_0_0t6
private theorem n11746_0_0j7 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t7
private theorem n11746_0_0j8 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t8
private theorem n11746_0_0j9 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11746_0_0v (by simp) n11746_0_0t9
private theorem n11746_0_0j4 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11746_valid endpointValue11747_valid endpointPass11746_4
private theorem n11746_0_0j10 : SpanFeatureComponent (atomOwner ⟨11746,by decide⟩) 140 (⟨193691,276480,by decide,by decide⟩ : ℚ) (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11746_valid endpointValue11747_valid endpointPass11746_10
theorem atomReplay11746 : Numerics.SpanFeatureBounds (atomOwner ⟨11746,by decide⟩) (atomSpan ⟨11746,by decide⟩) (atomLeft ⟨11746,by decide⟩) (atomRight ⟨11746,by decide⟩) := by
  have hs : atomSpan ⟨11746,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11746,by decide⟩ = (⟨193691,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11746,by decide⟩ = (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11746_0_0j0
  · exact n11746_0_0j1
  · exact n11746_0_0j2
  · exact n11746_0_0j3
  · exact n11746_0_0j4
  · exact n11746_0_0j5
  · exact n11746_0_0j6
  · exact n11746_0_0j7
  · exact n11746_0_0j8
  · exact n11746_0_0j9
  · exact n11746_0_0j10
private theorem n11747_0_0j0 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t0
private theorem n11747_0_0j1 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t1
private theorem n11747_0_0j2 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t2
private theorem n11747_0_0j3 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t3
private theorem n11747_0_0j5 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t5
private theorem n11747_0_0j6 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11747_0_0v (fun _ => activeSpan140) n11747_0_0t6
private theorem n11747_0_0j7 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t7
private theorem n11747_0_0j8 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t8
private theorem n11747_0_0j9 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11747_0_0v (by simp) n11747_0_0t9
private theorem n11747_0_0j4 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11747_valid endpointValue11748_valid endpointPass11747_4
private theorem n11747_0_0j10 : SpanFeatureComponent (atomOwner ⟨11747,by decide⟩) 140 (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) (⟨5876837,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11747_valid endpointValue11748_valid endpointPass11747_10
theorem atomReplay11747 : Numerics.SpanFeatureBounds (atomOwner ⟨11747,by decide⟩) (atomSpan ⟨11747,by decide⟩) (atomLeft ⟨11747,by decide⟩) (atomRight ⟨11747,by decide⟩) := by
  have hs : atomSpan ⟨11747,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11747,by decide⟩ = (⟨31734625951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11747,by decide⟩ = (⟨5876837,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11747_0_0j0
  · exact n11747_0_0j1
  · exact n11747_0_0j2
  · exact n11747_0_0j3
  · exact n11747_0_0j4
  · exact n11747_0_0j5
  · exact n11747_0_0j6
  · exact n11747_0_0j7
  · exact n11747_0_0j8
  · exact n11747_0_0j9
  · exact n11747_0_0j10
private theorem n11748_0_0j0 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t0
private theorem n11748_0_0j1 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t1
private theorem n11748_0_0j2 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t2
private theorem n11748_0_0j3 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t3
private theorem n11748_0_0j5 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t5
private theorem n11748_0_0j6 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11748_0_0v (fun _ => activeSpan140) n11748_0_0t6
private theorem n11748_0_0j7 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t7
private theorem n11748_0_0j8 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t8
private theorem n11748_0_0j9 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11748_0_0v (by simp) n11748_0_0t9
private theorem n11748_0_0j4 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11748_valid endpointValue11749_valid endpointPass11748_4
private theorem n11748_0_0j10 : SpanFeatureComponent (atomOwner ⟨11748,by decide⟩) 140 (⟨5876837,8388608,by decide,by decide⟩ : ℚ) (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11748_valid endpointValue11749_valid endpointPass11748_10
theorem atomReplay11748 : Numerics.SpanFeatureBounds (atomOwner ⟨11748,by decide⟩) (atomSpan ⟨11748,by decide⟩) (atomLeft ⟨11748,by decide⟩) (atomRight ⟨11748,by decide⟩) := by
  have hs : atomSpan ⟨11748,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11748,by decide⟩ = (⟨5876837,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11748,by decide⟩ = (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11748_0_0j0
  · exact n11748_0_0j1
  · exact n11748_0_0j2
  · exact n11748_0_0j3
  · exact n11748_0_0j4
  · exact n11748_0_0j5
  · exact n11748_0_0j6
  · exact n11748_0_0j7
  · exact n11748_0_0j8
  · exact n11748_0_0j9
  · exact n11748_0_0j10
private theorem n11749_0_0j0 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t0
private theorem n11749_0_0j1 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t1
private theorem n11749_0_0j2 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t2
private theorem n11749_0_0j3 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t3
private theorem n11749_0_0j5 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t5
private theorem n11749_0_0j6 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11749_0_0v (fun _ => activeSpan140) n11749_0_0t6
private theorem n11749_0_0j7 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t7
private theorem n11749_0_0j8 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t8
private theorem n11749_0_0j9 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11749_0_0v (by simp) n11749_0_0t9
private theorem n11749_0_0j4 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11749_valid endpointValue11750_valid endpointPass11749_4
private theorem n11749_0_0j10 : SpanFeatureComponent (atomOwner ⟨11749,by decide⟩) 140 (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) (⟨495867367,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11749_valid endpointValue11750_valid endpointPass11749_10
theorem atomReplay11749 : Numerics.SpanFeatureBounds (atomOwner ⟨11749,by decide⟩) (atomSpan ⟨11749,by decide⟩) (atomLeft ⟨11749,by decide⟩) (atomRight ⟨11749,by decide⟩) := by
  have hs : atomSpan ⟨11749,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11749,by decide⟩ = (⟨31735214981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11749,by decide⟩ = (⟨495867367,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11749_0_0j0
  · exact n11749_0_0j1
  · exact n11749_0_0j2
  · exact n11749_0_0j3
  · exact n11749_0_0j4
  · exact n11749_0_0j5
  · exact n11749_0_0j6
  · exact n11749_0_0j7
  · exact n11749_0_0j8
  · exact n11749_0_0j9
  · exact n11749_0_0j10
private theorem n11750_0_0j0 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t0
private theorem n11750_0_0j1 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t1
private theorem n11750_0_0j2 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t2
private theorem n11750_0_0j3 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t3
private theorem n11750_0_0j5 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t5
private theorem n11750_0_0j6 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11750_0_0v (fun _ => activeSpan140) n11750_0_0t6
private theorem n11750_0_0j7 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t7
private theorem n11750_0_0j8 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t8
private theorem n11750_0_0j9 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11750_0_0v (by simp) n11750_0_0t9
private theorem n11750_0_0j4 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11750_valid endpointValue11751_valid endpointPass11750_4
private theorem n11750_0_0j10 : SpanFeatureComponent (atomOwner ⟨11750,by decide⟩) 140 (⟨495867367,707788800,by decide,by decide⟩ : ℚ) (⟨235080069,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11750_valid endpointValue11751_valid endpointPass11750_10
theorem atomReplay11750 : Numerics.SpanFeatureBounds (atomOwner ⟨11750,by decide⟩) (atomSpan ⟨11750,by decide⟩) (atomLeft ⟨11750,by decide⟩) (atomRight ⟨11750,by decide⟩) := by
  have hs : atomSpan ⟨11750,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11750,by decide⟩ = (⟨495867367,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11750,by decide⟩ = (⟨235080069,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11750_0_0j0
  · exact n11750_0_0j1
  · exact n11750_0_0j2
  · exact n11750_0_0j3
  · exact n11750_0_0j4
  · exact n11750_0_0j5
  · exact n11750_0_0j6
  · exact n11750_0_0j7
  · exact n11750_0_0j8
  · exact n11750_0_0j9
  · exact n11750_0_0j10
private theorem n11751_0_0j0 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t0
private theorem n11751_0_0j1 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t1
private theorem n11751_0_0j2 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t2
private theorem n11751_0_0j3 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t3
private theorem n11751_0_0j5 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t5
private theorem n11751_0_0j6 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11751_0_0v (fun _ => activeSpan140) n11751_0_0t6
private theorem n11751_0_0j7 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t7
private theorem n11751_0_0j8 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t8
private theorem n11751_0_0j9 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11751_0_0v (by simp) n11751_0_0t9
private theorem n11751_0_0j4 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11751_valid endpointValue11752_valid endpointPass11751_4
private theorem n11751_0_0j10 : SpanFeatureComponent (atomOwner ⟨11751,by decide⟩) 140 (⟨235080069,335544320,by decide,by decide⟩ : ℚ) (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11751_valid endpointValue11752_valid endpointPass11751_10
theorem atomReplay11751 : Numerics.SpanFeatureBounds (atomOwner ⟨11751,by decide⟩) (atomSpan ⟨11751,by decide⟩) (atomLeft ⟨11751,by decide⟩) (atomRight ⟨11751,by decide⟩) := by
  have hs : atomSpan ⟨11751,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11751,by decide⟩ = (⟨235080069,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11751,by decide⟩ = (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11751_0_0j0
  · exact n11751_0_0j1
  · exact n11751_0_0j2
  · exact n11751_0_0j3
  · exact n11751_0_0j4
  · exact n11751_0_0j5
  · exact n11751_0_0j6
  · exact n11751_0_0j7
  · exact n11751_0_0j8
  · exact n11751_0_0j9
  · exact n11751_0_0j10
private theorem n11752_0_0j0 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t0
private theorem n11752_0_0j1 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t1
private theorem n11752_0_0j2 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t2
private theorem n11752_0_0j3 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t3
private theorem n11752_0_0j5 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t5
private theorem n11752_0_0j6 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11752_0_0v (fun _ => activeSpan140) n11752_0_0t6
private theorem n11752_0_0j7 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t7
private theorem n11752_0_0j8 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t8
private theorem n11752_0_0j9 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11752_0_0v (by simp) n11752_0_0t9
private theorem n11752_0_0j4 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11752_valid endpointValue11753_valid endpointPass11752_4
private theorem n11752_0_0j10 : SpanFeatureComponent (atomOwner ⟨11752,by decide⟩) 140 (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11752_valid endpointValue11753_valid endpointPass11752_10
theorem atomReplay11752 : Numerics.SpanFeatureBounds (atomOwner ⟨11752,by decide⟩) (atomSpan ⟨11752,by decide⟩) (atomLeft ⟨11752,by decide⟩) (atomRight ⟨11752,by decide⟩) := by
  have hs : atomSpan ⟨11752,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11752,by decide⟩ = (⟨3967013557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11752,by decide⟩ = (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11752_0_0j0
  · exact n11752_0_0j1
  · exact n11752_0_0j2
  · exact n11752_0_0j3
  · exact n11752_0_0j4
  · exact n11752_0_0j5
  · exact n11752_0_0j6
  · exact n11752_0_0j7
  · exact n11752_0_0j8
  · exact n11752_0_0j9
  · exact n11752_0_0j10
private theorem n11753_0_0j0 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t0
private theorem n11753_0_0j1 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t1
private theorem n11753_0_0j2 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t2
private theorem n11753_0_0j3 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t3
private theorem n11753_0_0j5 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t5
private theorem n11753_0_0j6 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11753_0_0v (fun _ => activeSpan140) n11753_0_0t6
private theorem n11753_0_0j7 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t7
private theorem n11753_0_0j8 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t8
private theorem n11753_0_0j9 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11753_0_0v (by simp) n11753_0_0t9
private theorem n11753_0_0j4 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11753_valid endpointValue11754_valid endpointPass11753_4
private theorem n11753_0_0j10 : SpanFeatureComponent (atomOwner ⟨11753,by decide⟩) 140 (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) (⟨2295769,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11753_valid endpointValue11754_valid endpointPass11753_10
theorem atomReplay11753 : Numerics.SpanFeatureBounds (atomOwner ⟨11753,by decide⟩) (atomSpan ⟨11753,by decide⟩) (atomLeft ⟨11753,by decide⟩) (atomRight ⟨11753,by decide⟩) := by
  have hs : atomSpan ⟨11753,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11753,by decide⟩ = (⟨6347281781,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11753,by decide⟩ = (⟨2295769,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11753_0_0j0
  · exact n11753_0_0j1
  · exact n11753_0_0j2
  · exact n11753_0_0j3
  · exact n11753_0_0j4
  · exact n11753_0_0j5
  · exact n11753_0_0j6
  · exact n11753_0_0j7
  · exact n11753_0_0j8
  · exact n11753_0_0j9
  · exact n11753_0_0j10
private theorem n11754_0_0j0 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t0
private theorem n11754_0_0j1 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t1
private theorem n11754_0_0j2 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t2
private theorem n11754_0_0j3 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t3
private theorem n11754_0_0j5 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t5
private theorem n11754_0_0j6 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11754_0_0v (fun _ => activeSpan140) n11754_0_0t6
private theorem n11754_0_0j7 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t7
private theorem n11754_0_0j8 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t8
private theorem n11754_0_0j9 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11754_0_0v (by simp) n11754_0_0t9
private theorem n11754_0_0j4 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11754_valid endpointValue11755_valid endpointPass11754_4
private theorem n11754_0_0j10 : SpanFeatureComponent (atomOwner ⟨11754,by decide⟩) 140 (⟨2295769,3276800,by decide,by decide⟩ : ℚ) (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11754_valid endpointValue11755_valid endpointPass11754_10
theorem atomReplay11754 : Numerics.SpanFeatureBounds (atomOwner ⟨11754,by decide⟩) (atomSpan ⟨11754,by decide⟩) (atomLeft ⟨11754,by decide⟩) (atomRight ⟨11754,by decide⟩) := by
  have hs : atomSpan ⟨11754,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11754,by decide⟩ = (⟨2295769,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11754,by decide⟩ = (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11754_0_0j0
  · exact n11754_0_0j1
  · exact n11754_0_0j2
  · exact n11754_0_0j3
  · exact n11754_0_0j4
  · exact n11754_0_0j5
  · exact n11754_0_0j6
  · exact n11754_0_0j7
  · exact n11754_0_0j8
  · exact n11754_0_0j9
  · exact n11754_0_0j10
private theorem n11755_0_0j0 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t0
private theorem n11755_0_0j1 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t1
private theorem n11755_0_0j2 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t2
private theorem n11755_0_0j3 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t3
private theorem n11755_0_0j5 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t5
private theorem n11755_0_0j6 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11755_0_0v (fun _ => activeSpan140) n11755_0_0t6
private theorem n11755_0_0j7 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t7
private theorem n11755_0_0j8 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t8
private theorem n11755_0_0j9 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11755_0_0v (by simp) n11755_0_0t9
private theorem n11755_0_0j4 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11755_valid endpointValue11756_valid endpointPass11755_4
private theorem n11755_0_0j10 : SpanFeatureComponent (atomOwner ⟨11755,by decide⟩) 140 (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11755_valid endpointValue11756_valid endpointPass11755_10
theorem atomReplay11755 : Numerics.SpanFeatureBounds (atomOwner ⟨11755,by decide⟩) (atomSpan ⟨11755,by decide⟩) (atomLeft ⟨11755,by decide⟩) (atomRight ⟨11755,by decide⟩) := by
  have hs : atomSpan ⟨11755,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11755,by decide⟩ = (⟨31737013703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11755,by decide⟩ = (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11755_0_0j0
  · exact n11755_0_0j1
  · exact n11755_0_0j2
  · exact n11755_0_0j3
  · exact n11755_0_0j4
  · exact n11755_0_0j5
  · exact n11755_0_0j6
  · exact n11755_0_0j7
  · exact n11755_0_0j8
  · exact n11755_0_0j9
  · exact n11755_0_0j10
private theorem n11756_0_0j0 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t0
private theorem n11756_0_0j1 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t1
private theorem n11756_0_0j2 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t2
private theorem n11756_0_0j3 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t3
private theorem n11756_0_0j5 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t5
private theorem n11756_0_0j6 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11756_0_0v (fun _ => activeSpan140) n11756_0_0t6
private theorem n11756_0_0j7 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t7
private theorem n11756_0_0j8 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t8
private theorem n11756_0_0j9 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11756_0_0v (by simp) n11756_0_0t9
private theorem n11756_0_0j4 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11756_valid endpointValue11757_valid endpointPass11756_4
private theorem n11756_0_0j10 : SpanFeatureComponent (atomOwner ⟨11756,by decide⟩) 140 (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11756_valid endpointValue11757_valid endpointPass11756_10
theorem atomReplay11756 : Numerics.SpanFeatureBounds (atomOwner ⟨11756,by decide⟩) (atomSpan ⟨11756,by decide⟩) (atomLeft ⟨11756,by decide⟩) (atomRight ⟨11756,by decide⟩) := by
  have hs : atomSpan ⟨11756,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11756,by decide⟩ = (⟨793432951,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11756,by decide⟩ = (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11756_0_0j0
  · exact n11756_0_0j1
  · exact n11756_0_0j2
  · exact n11756_0_0j3
  · exact n11756_0_0j4
  · exact n11756_0_0j5
  · exact n11756_0_0j6
  · exact n11756_0_0j7
  · exact n11756_0_0j8
  · exact n11756_0_0j9
  · exact n11756_0_0j10
private theorem n11757_0_0j0 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t0
private theorem n11757_0_0j1 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t1
private theorem n11757_0_0j2 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t2
private theorem n11757_0_0j3 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t3
private theorem n11757_0_0j5 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t5
private theorem n11757_0_0j6 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11757_0_0v (fun _ => activeSpan140) n11757_0_0t6
private theorem n11757_0_0j7 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t7
private theorem n11757_0_0j8 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t8
private theorem n11757_0_0j9 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11757_0_0v (by simp) n11757_0_0t9
private theorem n11757_0_0j4 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11757_valid endpointValue11758_valid endpointPass11757_4
private theorem n11757_0_0j10 : SpanFeatureComponent (atomOwner ⟨11757,by decide⟩) 140 (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) (⟨99181033,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11757_valid endpointValue11758_valid endpointPass11757_10
theorem atomReplay11757 : Numerics.SpanFeatureBounds (atomOwner ⟨11757,by decide⟩) (atomSpan ⟨11757,by decide⟩) (atomLeft ⟨11757,by decide⟩) (atomRight ⟨11757,by decide⟩) := by
  have hs : atomSpan ⟨11757,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11757,by decide⟩ = (⟨1175467543,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11757,by decide⟩ = (⟨99181033,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11757_0_0j0
  · exact n11757_0_0j1
  · exact n11757_0_0j2
  · exact n11757_0_0j3
  · exact n11757_0_0j4
  · exact n11757_0_0j5
  · exact n11757_0_0j6
  · exact n11757_0_0j7
  · exact n11757_0_0j8
  · exact n11757_0_0j9
  · exact n11757_0_0j10
private theorem n11758_0_0j0 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t0
private theorem n11758_0_0j1 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t1
private theorem n11758_0_0j2 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t2
private theorem n11758_0_0j3 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t3
private theorem n11758_0_0j5 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t5
private theorem n11758_0_0j6 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11758_0_0v (fun _ => activeSpan140) n11758_0_0t6
private theorem n11758_0_0j7 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t7
private theorem n11758_0_0j8 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t8
private theorem n11758_0_0j9 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11758_0_0v (by simp) n11758_0_0t9
private theorem n11758_0_0j4 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11758_valid endpointValue11759_valid endpointPass11758_4
private theorem n11758_0_0j10 : SpanFeatureComponent (atomOwner ⟨11758,by decide⟩) 140 (⟨99181033,141557760,by decide,by decide⟩ : ℚ) (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11758_valid endpointValue11759_valid endpointPass11758_10
theorem atomReplay11758 : Numerics.SpanFeatureBounds (atomOwner ⟨11758,by decide⟩) (atomSpan ⟨11758,by decide⟩) (atomLeft ⟨11758,by decide⟩) (atomRight ⟨11758,by decide⟩) := by
  have hs : atomSpan ⟨11758,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11758,by decide⟩ = (⟨99181033,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11758,by decide⟩ = (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11758_0_0j0
  · exact n11758_0_0j1
  · exact n11758_0_0j2
  · exact n11758_0_0j3
  · exact n11758_0_0j4
  · exact n11758_0_0j5
  · exact n11758_0_0j6
  · exact n11758_0_0j7
  · exact n11758_0_0j8
  · exact n11758_0_0j9
  · exact n11758_0_0j10
private theorem n11759_0_0j0 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t0
private theorem n11759_0_0j1 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t1
private theorem n11759_0_0j2 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t2
private theorem n11759_0_0j3 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t3
private theorem n11759_0_0j5 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t5
private theorem n11759_0_0j6 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11759_0_0v (fun _ => activeSpan140) n11759_0_0t6
private theorem n11759_0_0j7 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t7
private theorem n11759_0_0j8 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t8
private theorem n11759_0_0j9 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11759_0_0v (by simp) n11759_0_0t9
private theorem n11759_0_0j4 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11759_valid endpointValue11760_valid endpointPass11759_4
private theorem n11759_0_0j10 : SpanFeatureComponent (atomOwner ⟨11759,by decide⟩) 140 (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) (⟨146937723,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11759_valid endpointValue11760_valid endpointPass11759_10
theorem atomReplay11759 : Numerics.SpanFeatureBounds (atomOwner ⟨11759,by decide⟩) (atomSpan ⟨11759,by decide⟩) (atomLeft ⟨11759,by decide⟩) (atomRight ⟨11759,by decide⟩) := by
  have hs : atomSpan ⟨11759,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11759,by decide⟩ = (⟨31738238731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11759,by decide⟩ = (⟨146937723,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11759_0_0j0
  · exact n11759_0_0j1
  · exact n11759_0_0j2
  · exact n11759_0_0j3
  · exact n11759_0_0j4
  · exact n11759_0_0j5
  · exact n11759_0_0j6
  · exact n11759_0_0j7
  · exact n11759_0_0j8
  · exact n11759_0_0j9
  · exact n11759_0_0j10
private theorem n11760_0_0j0 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t0
private theorem n11760_0_0j1 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t1
private theorem n11760_0_0j2 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t2
private theorem n11760_0_0j3 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t3
private theorem n11760_0_0j5 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t5
private theorem n11760_0_0j6 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11760_0_0v (fun _ => activeSpan140) n11760_0_0t6
private theorem n11760_0_0j7 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t7
private theorem n11760_0_0j8 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t8
private theorem n11760_0_0j9 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11760_0_0v (by simp) n11760_0_0t9
private theorem n11760_0_0j4 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11760_valid endpointValue11761_valid endpointPass11760_4
private theorem n11760_0_0j10 : SpanFeatureComponent (atomOwner ⟨11760,by decide⟩) 140 (⟨146937723,209715200,by decide,by decide⟩ : ℚ) (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11760_valid endpointValue11761_valid endpointPass11760_10
theorem atomReplay11760 : Numerics.SpanFeatureBounds (atomOwner ⟨11760,by decide⟩) (atomSpan ⟨11760,by decide⟩) (atomLeft ⟨11760,by decide⟩) (atomRight ⟨11760,by decide⟩) := by
  have hs : atomSpan ⟨11760,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11760,by decide⟩ = (⟨146937723,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11760,by decide⟩ = (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11760_0_0j0
  · exact n11760_0_0j1
  · exact n11760_0_0j2
  · exact n11760_0_0j3
  · exact n11760_0_0j4
  · exact n11760_0_0j5
  · exact n11760_0_0j6
  · exact n11760_0_0j7
  · exact n11760_0_0j8
  · exact n11760_0_0j9
  · exact n11760_0_0j10
private theorem n11761_0_0j0 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t0
private theorem n11761_0_0j1 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t1
private theorem n11761_0_0j2 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t2
private theorem n11761_0_0j3 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t3
private theorem n11761_0_0j5 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t5
private theorem n11761_0_0j6 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11761_0_0v (fun _ => activeSpan140) n11761_0_0t6
private theorem n11761_0_0j7 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t7
private theorem n11761_0_0j8 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t8
private theorem n11761_0_0j9 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11761_0_0v (by simp) n11761_0_0t9
private theorem n11761_0_0j4 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11761_valid endpointValue11762_valid endpointPass11761_4
private theorem n11761_0_0j10 : SpanFeatureComponent (atomOwner ⟨11761,by decide⟩) 140 (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) (⟨7748821,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11761_valid endpointValue11762_valid endpointPass11761_10
theorem atomReplay11761 : Numerics.SpanFeatureBounds (atomOwner ⟨11761,by decide⟩) (atomSpan ⟨11761,by decide⟩) (atomLeft ⟨11761,by decide⟩) (atomRight ⟨11761,by decide⟩) := by
  have hs : atomSpan ⟨11761,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11761,by decide⟩ = (⟨6347771773,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11761,by decide⟩ = (⟨7748821,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11761_0_0j0
  · exact n11761_0_0j1
  · exact n11761_0_0j2
  · exact n11761_0_0j3
  · exact n11761_0_0j4
  · exact n11761_0_0j5
  · exact n11761_0_0j6
  · exact n11761_0_0j7
  · exact n11761_0_0j8
  · exact n11761_0_0j9
  · exact n11761_0_0j10
private theorem n11762_0_0j0 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t0
private theorem n11762_0_0j1 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t1
private theorem n11762_0_0j2 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t2
private theorem n11762_0_0j3 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t3
private theorem n11762_0_0j5 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t5
private theorem n11762_0_0j6 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11762_0_0v (fun _ => activeSpan140) n11762_0_0t6
private theorem n11762_0_0j7 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t7
private theorem n11762_0_0j8 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t8
private theorem n11762_0_0j9 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11762_0_0v (by simp) n11762_0_0t9
private theorem n11762_0_0j4 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11762_valid endpointValue11763_valid endpointPass11762_4
private theorem n11762_0_0j10 : SpanFeatureComponent (atomOwner ⟨11762,by decide⟩) 140 (⟨7748821,11059200,by decide,by decide⟩ : ℚ) (⟨235107289,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11762_valid endpointValue11763_valid endpointPass11762_10
theorem atomReplay11762 : Numerics.SpanFeatureBounds (atomOwner ⟨11762,by decide⟩) (atomSpan ⟨11762,by decide⟩) (atomLeft ⟨11762,by decide⟩) (atomRight ⟨11762,by decide⟩) := by
  have hs : atomSpan ⟨11762,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11762,by decide⟩ = (⟨7748821,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11762,by decide⟩ = (⟨235107289,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11762_0_0j0
  · exact n11762_0_0j1
  · exact n11762_0_0j2
  · exact n11762_0_0j3
  · exact n11762_0_0j4
  · exact n11762_0_0j5
  · exact n11762_0_0j6
  · exact n11762_0_0j7
  · exact n11762_0_0j8
  · exact n11762_0_0j9
  · exact n11762_0_0j10
private theorem n11763_0_0j0 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t0
private theorem n11763_0_0j1 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t1
private theorem n11763_0_0j2 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t2
private theorem n11763_0_0j3 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t3
private theorem n11763_0_0j5 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t5
private theorem n11763_0_0j6 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11763_0_0v (fun _ => activeSpan140) n11763_0_0t6
private theorem n11763_0_0j7 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t7
private theorem n11763_0_0j8 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t8
private theorem n11763_0_0j9 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11763_0_0v (by simp) n11763_0_0t9
private theorem n11763_0_0j4 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11763_valid endpointValue11764_valid endpointPass11763_4
private theorem n11763_0_0j10 : SpanFeatureComponent (atomOwner ⟨11763,by decide⟩) 140 (⟨235107289,335544320,by decide,by decide⟩ : ℚ) (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11763_valid endpointValue11764_valid endpointPass11763_10
theorem atomReplay11763 : Numerics.SpanFeatureBounds (atomOwner ⟨11763,by decide⟩) (atomSpan ⟨11763,by decide⟩) (atomLeft ⟨11763,by decide⟩) (atomRight ⟨11763,by decide⟩) := by
  have hs : atomSpan ⟨11763,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11763,by decide⟩ = (⟨235107289,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11763,by decide⟩ = (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11763_0_0j0
  · exact n11763_0_0j1
  · exact n11763_0_0j2
  · exact n11763_0_0j3
  · exact n11763_0_0j4
  · exact n11763_0_0j5
  · exact n11763_0_0j6
  · exact n11763_0_0j7
  · exact n11763_0_0j8
  · exact n11763_0_0j9
  · exact n11763_0_0j10
private theorem n11764_0_0j0 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t0
private theorem n11764_0_0j1 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t1
private theorem n11764_0_0j2 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t2
private theorem n11764_0_0j3 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t3
private theorem n11764_0_0j5 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t5
private theorem n11764_0_0j6 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11764_0_0v (fun _ => activeSpan140) n11764_0_0t6
private theorem n11764_0_0j7 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t7
private theorem n11764_0_0j8 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t8
private theorem n11764_0_0j9 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11764_0_0v (by simp) n11764_0_0t9
private theorem n11764_0_0j4 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11764_valid endpointValue11765_valid endpointPass11764_4
private theorem n11764_0_0j10 : SpanFeatureComponent (atomOwner ⟨11764,by decide⟩) 140 (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11764_valid endpointValue11765_valid endpointPass11764_10
theorem atomReplay11764 : Numerics.SpanFeatureBounds (atomOwner ⟨11764,by decide⟩) (atomSpan ⟨11764,by decide⟩) (atomLeft ⟨11764,by decide⟩) (atomRight ⟨11764,by decide⟩) := by
  have hs : atomSpan ⟨11764,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11764,by decide⟩ = (⟨3967474807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11764,by decide⟩ = (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11764_0_0j0
  · exact n11764_0_0j1
  · exact n11764_0_0j2
  · exact n11764_0_0j3
  · exact n11764_0_0j4
  · exact n11764_0_0j5
  · exact n11764_0_0j6
  · exact n11764_0_0j7
  · exact n11764_0_0j8
  · exact n11764_0_0j9
  · exact n11764_0_0j10
private theorem n11765_0_0j0 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t0
private theorem n11765_0_0j1 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t1
private theorem n11765_0_0j2 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t2
private theorem n11765_0_0j3 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t3
private theorem n11765_0_0j5 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t5
private theorem n11765_0_0j6 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11765_0_0v (fun _ => activeSpan140) n11765_0_0t6
private theorem n11765_0_0j7 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t7
private theorem n11765_0_0j8 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t8
private theorem n11765_0_0j9 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11765_0_0v (by simp) n11765_0_0t9
private theorem n11765_0_0j4 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11765_valid endpointValue11766_valid endpointPass11765_4
private theorem n11765_0_0j10 : SpanFeatureComponent (atomOwner ⟨11765,by decide⟩) 140 (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) (⟨3673661,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11765_valid endpointValue11766_valid endpointPass11765_10
theorem atomReplay11765 : Numerics.SpanFeatureBounds (atomOwner ⟨11765,by decide⟩) (atomSpan ⟨11765,by decide⟩) (atomLeft ⟨11765,by decide⟩) (atomRight ⟨11765,by decide⟩) := by
  have hs : atomSpan ⟨11765,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11765,by decide⟩ = (⟨31740114133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11765,by decide⟩ = (⟨3673661,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11765_0_0j0
  · exact n11765_0_0j1
  · exact n11765_0_0j2
  · exact n11765_0_0j3
  · exact n11765_0_0j4
  · exact n11765_0_0j5
  · exact n11765_0_0j6
  · exact n11765_0_0j7
  · exact n11765_0_0j8
  · exact n11765_0_0j9
  · exact n11765_0_0j10
private theorem n11766_0_0j0 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t0
private theorem n11766_0_0j1 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t1
private theorem n11766_0_0j2 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t2
private theorem n11766_0_0j3 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t3
private theorem n11766_0_0j5 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t5
private theorem n11766_0_0j6 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11766_0_0v (fun _ => activeSpan140) n11766_0_0t6
private theorem n11766_0_0j7 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t7
private theorem n11766_0_0j8 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t8
private theorem n11766_0_0j9 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11766_0_0v (by simp) n11766_0_0t9
private theorem n11766_0_0j4 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11766_valid endpointValue11767_valid endpointPass11766_4
private theorem n11766_0_0j10 : SpanFeatureComponent (atomOwner ⟨11766,by decide⟩) 140 (⟨3673661,5242880,by decide,by decide⟩ : ℚ) (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11766_valid endpointValue11767_valid endpointPass11766_10
theorem atomReplay11766 : Numerics.SpanFeatureBounds (atomOwner ⟨11766,by decide⟩) (atomSpan ⟨11766,by decide⟩) (atomLeft ⟨11766,by decide⟩) (atomRight ⟨11766,by decide⟩) := by
  have hs : atomSpan ⟨11766,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11766,by decide⟩ = (⟨3673661,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11766,by decide⟩ = (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11766_0_0j0
  · exact n11766_0_0j1
  · exact n11766_0_0j2
  · exact n11766_0_0j3
  · exact n11766_0_0j4
  · exact n11766_0_0j5
  · exact n11766_0_0j6
  · exact n11766_0_0j7
  · exact n11766_0_0j8
  · exact n11766_0_0j9
  · exact n11766_0_0j10
private theorem n11767_0_0j0 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t0
private theorem n11767_0_0j1 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t1
private theorem n11767_0_0j2 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t2
private theorem n11767_0_0j3 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t3
private theorem n11767_0_0j5 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t5
private theorem n11767_0_0j6 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11767_0_0v (fun _ => activeSpan140) n11767_0_0t6
private theorem n11767_0_0j7 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t7
private theorem n11767_0_0j8 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t8
private theorem n11767_0_0j9 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11767_0_0v (by simp) n11767_0_0t9
private theorem n11767_0_0j4 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11767_valid endpointValue11768_valid endpointPass11767_4
private theorem n11767_0_0j10 : SpanFeatureComponent (atomOwner ⟨11767,by decide⟩) 140 (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11767_valid endpointValue11768_valid endpointPass11767_10
theorem atomReplay11767 : Numerics.SpanFeatureBounds (atomOwner ⟨11767,by decide⟩) (atomSpan ⟨11767,by decide⟩) (atomLeft ⟨11767,by decide⟩) (atomRight ⟨11767,by decide⟩) := by
  have hs : atomSpan ⟨11767,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11767,by decide⟩ = (⟨31740749171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11767,by decide⟩ = (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11767_0_0j0
  · exact n11767_0_0j1
  · exact n11767_0_0j2
  · exact n11767_0_0j3
  · exact n11767_0_0j4
  · exact n11767_0_0j5
  · exact n11767_0_0j6
  · exact n11767_0_0j7
  · exact n11767_0_0j8
  · exact n11767_0_0j9
  · exact n11767_0_0j10
private theorem n11768_0_0j0 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t0
private theorem n11768_0_0j1 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t1
private theorem n11768_0_0j2 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t2
private theorem n11768_0_0j3 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t3
private theorem n11768_0_0j5 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t5
private theorem n11768_0_0j6 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11768_0_0v (fun _ => activeSpan140) n11768_0_0t6
private theorem n11768_0_0j7 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t7
private theorem n11768_0_0j8 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t8
private theorem n11768_0_0j9 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11768_0_0v (by simp) n11768_0_0t9
private theorem n11768_0_0j4 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11768_valid endpointValue11769_valid endpointPass11768_4
private theorem n11768_0_0j10 : SpanFeatureComponent (atomOwner ⟨11768,by decide⟩) 140 (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11768_valid endpointValue11769_valid endpointPass11768_10
theorem atomReplay11768 : Numerics.SpanFeatureBounds (atomOwner ⟨11768,by decide⟩) (atomSpan ⟨11768,by decide⟩) (atomLeft ⟨11768,by decide⟩) (atomRight ⟨11768,by decide⟩) := by
  have hs : atomSpan ⟨11768,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11768,by decide⟩ = (⟨793526713,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11768,by decide⟩ = (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11768_0_0j0
  · exact n11768_0_0j1
  · exact n11768_0_0j2
  · exact n11768_0_0j3
  · exact n11768_0_0j4
  · exact n11768_0_0j5
  · exact n11768_0_0j6
  · exact n11768_0_0j7
  · exact n11768_0_0j8
  · exact n11768_0_0j9
  · exact n11768_0_0j10
private theorem n11769_0_0j0 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t0
private theorem n11769_0_0j1 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t1
private theorem n11769_0_0j2 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t2
private theorem n11769_0_0j3 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t3
private theorem n11769_0_0j5 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t5
private theorem n11769_0_0j6 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11769_0_0v (fun _ => activeSpan140) n11769_0_0t6
private theorem n11769_0_0j7 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t7
private theorem n11769_0_0j8 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t8
private theorem n11769_0_0j9 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11769_0_0v (by simp) n11769_0_0t9
private theorem n11769_0_0j4 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11769_valid endpointValue11770_valid endpointPass11769_4
private theorem n11769_0_0j10 : SpanFeatureComponent (atomOwner ⟨11769,by decide⟩) 140 (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) (⟨61995529,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11769_valid endpointValue11770_valid endpointPass11769_10
theorem atomReplay11769 : Numerics.SpanFeatureBounds (atomOwner ⟨11769,by decide⟩) (atomSpan ⟨11769,by decide⟩) (atomLeft ⟨11769,by decide⟩) (atomRight ⟨11769,by decide⟩) := by
  have hs : atomSpan ⟨11769,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11769,by decide⟩ = (⟨1175607003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11769,by decide⟩ = (⟨61995529,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11769_0_0j0
  · exact n11769_0_0j1
  · exact n11769_0_0j2
  · exact n11769_0_0j3
  · exact n11769_0_0j4
  · exact n11769_0_0j5
  · exact n11769_0_0j6
  · exact n11769_0_0j7
  · exact n11769_0_0j8
  · exact n11769_0_0j9
  · exact n11769_0_0j10
private theorem n11770_0_0j0 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t0
private theorem n11770_0_0j1 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t1
private theorem n11770_0_0j2 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t2
private theorem n11770_0_0j3 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t3
private theorem n11770_0_0j5 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t5
private theorem n11770_0_0j6 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11770_0_0v (fun _ => activeSpan140) n11770_0_0t6
private theorem n11770_0_0j7 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t7
private theorem n11770_0_0j8 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t8
private theorem n11770_0_0j9 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11770_0_0v (by simp) n11770_0_0t9
private theorem n11770_0_0j4 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11770_valid endpointValue11771_valid endpointPass11770_4
private theorem n11770_0_0j10 : SpanFeatureComponent (atomOwner ⟨11770,by decide⟩) 140 (⟨61995529,88473600,by decide,by decide⟩ : ℚ) (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11770_valid endpointValue11771_valid endpointPass11770_10
theorem atomReplay11770 : Numerics.SpanFeatureBounds (atomOwner ⟨11770,by decide⟩) (atomSpan ⟨11770,by decide⟩) (atomLeft ⟨11770,by decide⟩) (atomRight ⟨11770,by decide⟩) := by
  have hs : atomSpan ⟨11770,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11770,by decide⟩ = (⟨61995529,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11770,by decide⟩ = (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11770_0_0j0
  · exact n11770_0_0j1
  · exact n11770_0_0j2
  · exact n11770_0_0j3
  · exact n11770_0_0j4
  · exact n11770_0_0j5
  · exact n11770_0_0j6
  · exact n11770_0_0j7
  · exact n11770_0_0j8
  · exact n11770_0_0j9
  · exact n11770_0_0j10
private theorem n11771_0_0j0 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t0
private theorem n11771_0_0j1 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t1
private theorem n11771_0_0j2 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t2
private theorem n11771_0_0j3 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t3
private theorem n11771_0_0j5 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t5
private theorem n11771_0_0j6 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11771_0_0v (fun _ => activeSpan140) n11771_0_0t6
private theorem n11771_0_0j7 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t7
private theorem n11771_0_0j8 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t8
private theorem n11771_0_0j9 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11771_0_0v (by simp) n11771_0_0t9
private theorem n11771_0_0j4 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11771_valid endpointValue11772_valid endpointPass11771_4
private theorem n11771_0_0j10 : SpanFeatureComponent (atomOwner ⟨11771,by decide⟩) 140 (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) (⟨146955361,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11771_valid endpointValue11772_valid endpointPass11771_10
theorem atomReplay11771 : Numerics.SpanFeatureBounds (atomOwner ⟨11771,by decide⟩) (atomSpan ⟨11771,by decide⟩) (atomLeft ⟨11771,by decide⟩) (atomRight ⟨11771,by decide⟩) := by
  have hs : atomSpan ⟨11771,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11771,by decide⟩ = (⟨6348406763,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11771,by decide⟩ = (⟨146955361,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11771_0_0j0
  · exact n11771_0_0j1
  · exact n11771_0_0j2
  · exact n11771_0_0j3
  · exact n11771_0_0j4
  · exact n11771_0_0j5
  · exact n11771_0_0j6
  · exact n11771_0_0j7
  · exact n11771_0_0j8
  · exact n11771_0_0j9
  · exact n11771_0_0j10
private theorem n11772_0_0j0 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t0
private theorem n11772_0_0j1 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t1
private theorem n11772_0_0j2 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t2
private theorem n11772_0_0j3 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t3
private theorem n11772_0_0j5 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t5
private theorem n11772_0_0j6 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11772_0_0v (fun _ => activeSpan140) n11772_0_0t6
private theorem n11772_0_0j7 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t7
private theorem n11772_0_0j8 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t8
private theorem n11772_0_0j9 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11772_0_0v (by simp) n11772_0_0t9
private theorem n11772_0_0j4 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11772_valid endpointValue11773_valid endpointPass11772_4
private theorem n11772_0_0j10 : SpanFeatureComponent (atomOwner ⟨11772,by decide⟩) 140 (⟨146955361,209715200,by decide,by decide⟩ : ℚ) (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11772_valid endpointValue11773_valid endpointPass11772_10
theorem atomReplay11772 : Numerics.SpanFeatureBounds (atomOwner ⟨11772,by decide⟩) (atomSpan ⟨11772,by decide⟩) (atomLeft ⟨11772,by decide⟩) (atomRight ⟨11772,by decide⟩) := by
  have hs : atomSpan ⟨11772,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11772,by decide⟩ = (⟨146955361,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11772,by decide⟩ = (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11772_0_0j0
  · exact n11772_0_0j1
  · exact n11772_0_0j2
  · exact n11772_0_0j3
  · exact n11772_0_0j4
  · exact n11772_0_0j5
  · exact n11772_0_0j6
  · exact n11772_0_0j7
  · exact n11772_0_0j8
  · exact n11772_0_0j9
  · exact n11772_0_0j10
private theorem n11773_0_0j0 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t0
private theorem n11773_0_0j1 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t1
private theorem n11773_0_0j2 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t2
private theorem n11773_0_0j3 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t3
private theorem n11773_0_0j5 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t5
private theorem n11773_0_0j6 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11773_0_0v (fun _ => activeSpan140) n11773_0_0t6
private theorem n11773_0_0j7 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t7
private theorem n11773_0_0j8 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t8
private theorem n11773_0_0j9 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11773_0_0v (by simp) n11773_0_0t9
private theorem n11773_0_0j4 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11773_valid endpointValue11774_valid endpointPass11773_4
private theorem n11773_0_0j10 : SpanFeatureComponent (atomOwner ⟨11773,by decide⟩) 140 (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) (⟨495984529,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11773_valid endpointValue11774_valid endpointPass11773_10
theorem atomReplay11773 : Numerics.SpanFeatureBounds (atomOwner ⟨11773,by decide⟩) (atomSpan ⟨11773,by decide⟩) (atomLeft ⟨11773,by decide⟩) (atomRight ⟨11773,by decide⟩) := by
  have hs : atomSpan ⟨11773,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11773,by decide⟩ = (⟨1269707333,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11773,by decide⟩ = (⟨495984529,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11773_0_0j0
  · exact n11773_0_0j1
  · exact n11773_0_0j2
  · exact n11773_0_0j3
  · exact n11773_0_0j4
  · exact n11773_0_0j5
  · exact n11773_0_0j6
  · exact n11773_0_0j7
  · exact n11773_0_0j8
  · exact n11773_0_0j9
  · exact n11773_0_0j10
private theorem n11774_0_0j0 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t0
private theorem n11774_0_0j1 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t1
private theorem n11774_0_0j2 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t2
private theorem n11774_0_0j3 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t3
private theorem n11774_0_0j5 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t5
private theorem n11774_0_0j6 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11774_0_0v (fun _ => activeSpan140) n11774_0_0t6
private theorem n11774_0_0j7 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t7
private theorem n11774_0_0j8 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t8
private theorem n11774_0_0j9 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11774_0_0v (by simp) n11774_0_0t9
private theorem n11774_0_0j4 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11774_valid endpointValue11775_valid endpointPass11774_4
private theorem n11774_0_0j10 : SpanFeatureComponent (atomOwner ⟨11774,by decide⟩) 140 (⟨495984529,707788800,by decide,by decide⟩ : ℚ) (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11774_valid endpointValue11775_valid endpointPass11774_10
theorem atomReplay11774 : Numerics.SpanFeatureBounds (atomOwner ⟨11774,by decide⟩) (atomSpan ⟨11774,by decide⟩) (atomLeft ⟨11774,by decide⟩) (atomRight ⟨11774,by decide⟩) := by
  have hs : atomSpan ⟨11774,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11774,by decide⟩ = (⟨495984529,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11774,by decide⟩ = (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11774_0_0j0
  · exact n11774_0_0j1
  · exact n11774_0_0j2
  · exact n11774_0_0j3
  · exact n11774_0_0j4
  · exact n11774_0_0j5
  · exact n11774_0_0j6
  · exact n11774_0_0j7
  · exact n11774_0_0j8
  · exact n11774_0_0j9
  · exact n11774_0_0j10
private theorem n11775_0_0j0 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t0
private theorem n11775_0_0j1 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t1
private theorem n11775_0_0j2 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t2
private theorem n11775_0_0j3 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t3
private theorem n11775_0_0j5 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t5
private theorem n11775_0_0j6 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11775_0_0v (fun _ => activeSpan140) n11775_0_0t6
private theorem n11775_0_0j7 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t7
private theorem n11775_0_0j8 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t8
private theorem n11775_0_0j9 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11775_0_0v (by simp) n11775_0_0t9
private theorem n11775_0_0j4 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11775_valid endpointValue11776_valid endpointPass11775_4
private theorem n11775_0_0j10 : SpanFeatureComponent (atomOwner ⟨11775,by decide⟩) 140 (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11775_valid endpointValue11776_valid endpointPass11775_10
theorem atomReplay11775 : Numerics.SpanFeatureBounds (atomOwner ⟨11775,by decide⟩) (atomSpan ⟨11775,by decide⟩) (atomLeft ⟨11775,by decide⟩) (atomRight ⟨11775,by decide⟩) := by
  have hs : atomSpan ⟨11775,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11775,by decide⟩ = (⟨1175679169,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11775,by decide⟩ = (⟨793591661,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11775_0_0j0
  · exact n11775_0_0j1
  · exact n11775_0_0j2
  · exact n11775_0_0j3
  · exact n11775_0_0j4
  · exact n11775_0_0j5
  · exact n11775_0_0j6
  · exact n11775_0_0j7
  · exact n11775_0_0j8
  · exact n11775_0_0j9
  · exact n11775_0_0j10

theorem replayPart367 : CoversIndices AtomReplayed 11744 11776 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11744 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11744
  · intro h
    exact atomReplay11745
  · intro h
    exact atomReplay11746
  · intro h
    exact atomReplay11747
  · intro h
    exact atomReplay11748
  · intro h
    exact atomReplay11749
  · intro h
    exact atomReplay11750
  · intro h
    exact atomReplay11751
  · intro h
    exact atomReplay11752
  · intro h
    exact atomReplay11753
  · intro h
    exact atomReplay11754
  · intro h
    exact atomReplay11755
  · intro h
    exact atomReplay11756
  · intro h
    exact atomReplay11757
  · intro h
    exact atomReplay11758
  · intro h
    exact atomReplay11759
  · intro h
    exact atomReplay11760
  · intro h
    exact atomReplay11761
  · intro h
    exact atomReplay11762
  · intro h
    exact atomReplay11763
  · intro h
    exact atomReplay11764
  · intro h
    exact atomReplay11765
  · intro h
    exact atomReplay11766
  · intro h
    exact atomReplay11767
  · intro h
    exact atomReplay11768
  · intro h
    exact atomReplay11769
  · intro h
    exact atomReplay11770
  · intro h
    exact atomReplay11771
  · intro h
    exact atomReplay11772
  · intro h
    exact atomReplay11773
  · intro h
    exact atomReplay11774
  · intro h
    exact atomReplay11775
end Frankl.CertificateFeature
