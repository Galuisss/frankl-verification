import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part144
import Frankl.CertificateFeatureReplay.Part142
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4608_0_0j0 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t0
private theorem n4608_0_0j1 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t1
private theorem n4608_0_0j2 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t2
private theorem n4608_0_0j3 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t3
private theorem n4608_0_0j5 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t5
private theorem n4608_0_0j6 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4608_0_0v (fun _ => activeSpan127) n4608_0_0t6
private theorem n4608_0_0j7 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t7
private theorem n4608_0_0j8 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t8
private theorem n4608_0_0j9 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4608_0_0v (by simp) n4608_0_0t9
private theorem n4608_0_0j4 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4608_valid endpointValue4609_valid endpointPass4608_4
private theorem n4608_0_0j10 : SpanFeatureComponent (atomOwner ⟨4608,by decide⟩) 127 (⟨26750951,41943040,by decide,by decide⟩ : ℚ) (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4608_valid endpointValue4609_valid endpointPass4608_10
theorem atomReplay4608 : Numerics.SpanFeatureBounds (atomOwner ⟨4608,by decide⟩) (atomSpan ⟨4608,by decide⟩) (atomLeft ⟨4608,by decide⟩) (atomRight ⟨4608,by decide⟩) := by
  have hs : atomSpan ⟨4608,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4608,by decide⟩ = (⟨26750951,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4608,by decide⟩ = (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4608_0_0j0
  · exact n4608_0_0j1
  · exact n4608_0_0j2
  · exact n4608_0_0j3
  · exact n4608_0_0j4
  · exact n4608_0_0j5
  · exact n4608_0_0j6
  · exact n4608_0_0j7
  · exact n4608_0_0j8
  · exact n4608_0_0j9
  · exact n4608_0_0j10
private theorem n4609_0_0j0 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t0
private theorem n4609_0_0j1 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t1
private theorem n4609_0_0j2 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t2
private theorem n4609_0_0j3 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t3
private theorem n4609_0_0j5 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t5
private theorem n4609_0_0j6 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4609_0_0v (fun _ => activeSpan127) n4609_0_0t6
private theorem n4609_0_0j7 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t7
private theorem n4609_0_0j8 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t8
private theorem n4609_0_0j9 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4609_0_0v (by simp) n4609_0_0t9
private theorem n4609_0_0j4 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4609_valid endpointValue4610_valid endpointPass4609_4
private theorem n4609_0_0j10 : SpanFeatureComponent (atomOwner ⟨4609,by decide⟩) 127 (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) (⟨881711,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4609_valid endpointValue4610_valid endpointPass4609_10
theorem atomReplay4609 : Numerics.SpanFeatureBounds (atomOwner ⟨4609,by decide⟩) (atomSpan ⟨4609,by decide⟩) (atomLeft ⟨4609,by decide⟩) (atomRight ⟨4609,by decide⟩) := by
  have hs : atomSpan ⟨4609,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4609,by decide⟩ = (⟨28891466657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4609,by decide⟩ = (⟨881711,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4609_0_0j0
  · exact n4609_0_0j1
  · exact n4609_0_0j2
  · exact n4609_0_0j3
  · exact n4609_0_0j4
  · exact n4609_0_0j5
  · exact n4609_0_0j6
  · exact n4609_0_0j7
  · exact n4609_0_0j8
  · exact n4609_0_0j9
  · exact n4609_0_0j10
private theorem n4610_0_0j0 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t0
private theorem n4610_0_0j1 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t1
private theorem n4610_0_0j2 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t2
private theorem n4610_0_0j3 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t3
private theorem n4610_0_0j5 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t5
private theorem n4610_0_0j6 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4610_0_0v (fun _ => activeSpan127) n4610_0_0t6
private theorem n4610_0_0j7 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t7
private theorem n4610_0_0j8 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t8
private theorem n4610_0_0j9 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4610_0_0v (by simp) n4610_0_0t9
private theorem n4610_0_0j4 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4610_valid endpointValue4611_valid endpointPass4610_4
private theorem n4610_0_0j10 : SpanFeatureComponent (atomOwner ⟨4610,by decide⟩) 127 (⟨881711,1382400,by decide,by decide⟩ : ℚ) (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4610_valid endpointValue4611_valid endpointPass4610_10
theorem atomReplay4610 : Numerics.SpanFeatureBounds (atomOwner ⟨4610,by decide⟩) (atomSpan ⟨4610,by decide⟩) (atomLeft ⟨4610,by decide⟩) (atomRight ⟨4610,by decide⟩) := by
  have hs : atomSpan ⟨4610,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4610,by decide⟩ = (⟨881711,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4610,by decide⟩ = (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4610_0_0j0
  · exact n4610_0_0j1
  · exact n4610_0_0j2
  · exact n4610_0_0j3
  · exact n4610_0_0j4
  · exact n4610_0_0j5
  · exact n4610_0_0j6
  · exact n4610_0_0j7
  · exact n4610_0_0j8
  · exact n4610_0_0j9
  · exact n4610_0_0j10
private theorem n4611_0_0j0 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t0
private theorem n4611_0_0j1 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t1
private theorem n4611_0_0j2 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t2
private theorem n4611_0_0j3 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t3
private theorem n4611_0_0j5 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t5
private theorem n4611_0_0j6 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4611_0_0v (fun _ => activeSpan127) n4611_0_0t6
private theorem n4611_0_0j7 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t7
private theorem n4611_0_0j8 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t8
private theorem n4611_0_0j9 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4611_0_0v (by simp) n4611_0_0t9
private theorem n4611_0_0j4 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4611_valid endpointValue4612_valid endpointPass4611_4
private theorem n4611_0_0j10 : SpanFeatureComponent (atomOwner ⟨4611,by decide⟩) 127 (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4611_valid endpointValue4612_valid endpointPass4611_10
theorem atomReplay4611 : Numerics.SpanFeatureBounds (atomOwner ⟨4611,by decide⟩) (atomSpan ⟨4611,by decide⟩) (atomLeft ⟨4611,by decide⟩) (atomRight ⟨4611,by decide⟩) := by
  have hs : atomSpan ⟨4611,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4611,by decide⟩ = (⟨1070086861,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4611,by decide⟩ = (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4611_0_0j0
  · exact n4611_0_0j1
  · exact n4611_0_0j2
  · exact n4611_0_0j3
  · exact n4611_0_0j4
  · exact n4611_0_0j5
  · exact n4611_0_0j6
  · exact n4611_0_0j7
  · exact n4611_0_0j8
  · exact n4611_0_0j9
  · exact n4611_0_0j10
private theorem n4612_0_0j0 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t0
private theorem n4612_0_0j1 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t1
private theorem n4612_0_0j2 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t2
private theorem n4612_0_0j3 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t3
private theorem n4612_0_0j5 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t5
private theorem n4612_0_0j6 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4612_0_0v (fun _ => activeSpan127) n4612_0_0t6
private theorem n4612_0_0j7 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t7
private theorem n4612_0_0j8 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t8
private theorem n4612_0_0j9 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4612_0_0v (by simp) n4612_0_0t9
private theorem n4612_0_0j4 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4612_valid endpointValue4613_valid endpointPass4612_4
private theorem n4612_0_0j10 : SpanFeatureComponent (atomOwner ⟨4612,by decide⟩) 127 (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4612_valid endpointValue4613_valid endpointPass4612_10
theorem atomReplay4612 : Numerics.SpanFeatureBounds (atomOwner ⟨4612,by decide⟩) (atomSpan ⟨4612,by decide⟩) (atomLeft ⟨4612,by decide⟩) (atomRight ⟨4612,by decide⟩) := by
  have hs : atomSpan ⟨4612,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4612,by decide⟩ = (⟨3611598031,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4612,by decide⟩ = (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4612_0_0j0
  · exact n4612_0_0j1
  · exact n4612_0_0j2
  · exact n4612_0_0j3
  · exact n4612_0_0j4
  · exact n4612_0_0j5
  · exact n4612_0_0j6
  · exact n4612_0_0j7
  · exact n4612_0_0j8
  · exact n4612_0_0j9
  · exact n4612_0_0j10
private theorem n4613_0_0j0 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t0
private theorem n4613_0_0j1 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t1
private theorem n4613_0_0j2 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t2
private theorem n4613_0_0j3 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t3
private theorem n4613_0_0j5 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t5
private theorem n4613_0_0j6 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4613_0_0v (fun _ => activeSpan127) n4613_0_0t6
private theorem n4613_0_0j7 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t7
private theorem n4613_0_0j8 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t8
private theorem n4613_0_0j9 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4613_0_0v (by simp) n4613_0_0t9
private theorem n4613_0_0j4 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4613_valid endpointValue4614_valid endpointPass4613_4
private theorem n4613_0_0j10 : SpanFeatureComponent (atomOwner ⟨4613,by decide⟩) 127 (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) (⟨16720869,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4613_valid endpointValue4614_valid endpointPass4613_10
theorem atomReplay4613 : Numerics.SpanFeatureBounds (atomOwner ⟨4613,by decide⟩) (atomSpan ⟨4613,by decide⟩) (atomLeft ⟨4613,by decide⟩) (atomRight ⟨4613,by decide⟩) := by
  have hs : atomSpan ⟨4613,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4613,by decide⟩ = (⟨5778644609,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4613,by decide⟩ = (⟨16720869,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4613_0_0j0
  · exact n4613_0_0j1
  · exact n4613_0_0j2
  · exact n4613_0_0j3
  · exact n4613_0_0j4
  · exact n4613_0_0j5
  · exact n4613_0_0j6
  · exact n4613_0_0j7
  · exact n4613_0_0j8
  · exact n4613_0_0j9
  · exact n4613_0_0j10
private theorem n4614_0_0j0 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t0
private theorem n4614_0_0j1 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t1
private theorem n4614_0_0j2 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t2
private theorem n4614_0_0j3 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t3
private theorem n4614_0_0j5 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t5
private theorem n4614_0_0j6 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4614_0_0v (fun _ => activeSpan127) n4614_0_0t6
private theorem n4614_0_0j7 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t7
private theorem n4614_0_0j8 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t8
private theorem n4614_0_0j9 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4614_0_0v (by simp) n4614_0_0t9
private theorem n4614_0_0j4 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4614_valid endpointValue4615_valid endpointPass4614_4
private theorem n4614_0_0j10 : SpanFeatureComponent (atomOwner ⟨4614,by decide⟩) 127 (⟨16720869,26214400,by decide,by decide⟩ : ℚ) (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4614_valid endpointValue4615_valid endpointPass4614_10
theorem atomReplay4614 : Numerics.SpanFeatureBounds (atomOwner ⟨4614,by decide⟩) (atomSpan ⟨4614,by decide⟩) (atomLeft ⟨4614,by decide⟩) (atomRight ⟨4614,by decide⟩) := by
  have hs : atomSpan ⟨4614,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4614,by decide⟩ = (⟨16720869,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4614,by decide⟩ = (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4614_0_0j0
  · exact n4614_0_0j1
  · exact n4614_0_0j2
  · exact n4614_0_0j3
  · exact n4614_0_0j4
  · exact n4614_0_0j5
  · exact n4614_0_0j6
  · exact n4614_0_0j7
  · exact n4614_0_0j8
  · exact n4614_0_0j9
  · exact n4614_0_0j10
private theorem n4615_0_0j0 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t0
private theorem n4615_0_0j1 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t1
private theorem n4615_0_0j2 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t2
private theorem n4615_0_0j3 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t3
private theorem n4615_0_0j5 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t5
private theorem n4615_0_0j6 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4615_0_0v (fun _ => activeSpan127) n4615_0_0t6
private theorem n4615_0_0j7 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t7
private theorem n4615_0_0j8 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t8
private theorem n4615_0_0j9 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4615_0_0v (by simp) n4615_0_0t9
private theorem n4615_0_0j4 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4615_valid endpointValue4616_valid endpointPass4615_4
private theorem n4615_0_0j10 : SpanFeatureComponent (atomOwner ⟨4615,by decide⟩) 127 (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4615_valid endpointValue4616_valid endpointPass4615_10
theorem atomReplay4615 : Numerics.SpanFeatureBounds (atomOwner ⟨4615,by decide⟩) (atomSpan ⟨4615,by decide⟩) (atomLeft ⟨4615,by decide⟩) (atomRight ⟨4615,by decide⟩) := by
  have hs : atomSpan ⟨4615,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4615,by decide⟩ = (⟨28894100003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4615,by decide⟩ = (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4615_0_0j0
  · exact n4615_0_0j1
  · exact n4615_0_0j2
  · exact n4615_0_0j3
  · exact n4615_0_0j4
  · exact n4615_0_0j5
  · exact n4615_0_0j6
  · exact n4615_0_0j7
  · exact n4615_0_0j8
  · exact n4615_0_0j9
  · exact n4615_0_0j10
private theorem n4616_0_0j0 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t0
private theorem n4616_0_0j1 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t1
private theorem n4616_0_0j2 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t2
private theorem n4616_0_0j3 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t3
private theorem n4616_0_0j5 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t5
private theorem n4616_0_0j6 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4616_0_0v (fun _ => activeSpan127) n4616_0_0t6
private theorem n4616_0_0j7 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t7
private theorem n4616_0_0j8 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t8
private theorem n4616_0_0j9 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4616_0_0v (by simp) n4616_0_0t9
private theorem n4616_0_0j4 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4616_valid endpointValue4617_valid endpointPass4616_4
private theorem n4616_0_0j10 : SpanFeatureComponent (atomOwner ⟨4616,by decide⟩) 127 (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4616_valid endpointValue4617_valid endpointPass4616_10
theorem atomReplay4616 : Numerics.SpanFeatureBounds (atomOwner ⟨4616,by decide⟩) (atomSpan ⟨4616,by decide⟩) (atomLeft ⟨4616,by decide⟩) (atomRight ⟨4616,by decide⟩) := by
  have hs : atomSpan ⟨4616,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4616,by decide⟩ = (⟨3611817269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4616,by decide⟩ = (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4616_0_0j0
  · exact n4616_0_0j1
  · exact n4616_0_0j2
  · exact n4616_0_0j3
  · exact n4616_0_0j4
  · exact n4616_0_0j5
  · exact n4616_0_0j6
  · exact n4616_0_0j7
  · exact n4616_0_0j8
  · exact n4616_0_0j9
  · exact n4616_0_0j10
private theorem n4617_0_0j0 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t0
private theorem n4617_0_0j1 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t1
private theorem n4617_0_0j2 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t2
private theorem n4617_0_0j3 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t3
private theorem n4617_0_0j5 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t5
private theorem n4617_0_0j6 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4617_0_0v (fun _ => activeSpan127) n4617_0_0t6
private theorem n4617_0_0j7 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t7
private theorem n4617_0_0j8 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t8
private theorem n4617_0_0j9 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4617_0_0v (by simp) n4617_0_0t9
private theorem n4617_0_0j4 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4617_valid endpointValue4618_valid endpointPass4617_4
private theorem n4617_0_0j10 : SpanFeatureComponent (atomOwner ⟨4617,by decide⟩) 127 (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) (⟨11287271,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4617_valid endpointValue4618_valid endpointPass4617_10
theorem atomReplay4617 : Numerics.SpanFeatureBounds (atomOwner ⟨4617,by decide⟩) (atomSpan ⟨4617,by decide⟩) (atomLeft ⟨4617,by decide⟩) (atomRight ⟨4617,by decide⟩) := by
  have hs : atomSpan ⟨4617,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4617,by decide⟩ = (⟨1070184299,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4617,by decide⟩ = (⟨11287271,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4617_0_0j0
  · exact n4617_0_0j1
  · exact n4617_0_0j2
  · exact n4617_0_0j3
  · exact n4617_0_0j4
  · exact n4617_0_0j5
  · exact n4617_0_0j6
  · exact n4617_0_0j7
  · exact n4617_0_0j8
  · exact n4617_0_0j9
  · exact n4617_0_0j10
private theorem n4618_0_0j0 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t0
private theorem n4618_0_0j1 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t1
private theorem n4618_0_0j2 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t2
private theorem n4618_0_0j3 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t3
private theorem n4618_0_0j5 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t5
private theorem n4618_0_0j6 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4618_0_0v (fun _ => activeSpan127) n4618_0_0t6
private theorem n4618_0_0j7 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t7
private theorem n4618_0_0j8 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t8
private theorem n4618_0_0j9 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4618_0_0v (by simp) n4618_0_0t9
private theorem n4618_0_0j4 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4618_valid endpointValue4619_valid endpointPass4618_4
private theorem n4618_0_0j10 : SpanFeatureComponent (atomOwner ⟨4618,by decide⟩) 127 (⟨11287271,17694720,by decide,by decide⟩ : ℚ) (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4618_valid endpointValue4619_valid endpointPass4618_10
theorem atomReplay4618 : Numerics.SpanFeatureBounds (atomOwner ⟨4618,by decide⟩) (atomSpan ⟨4618,by decide⟩) (atomLeft ⟨4618,by decide⟩) (atomRight ⟨4618,by decide⟩) := by
  have hs : atomSpan ⟨4618,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4618,by decide⟩ = (⟨11287271,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4618,by decide⟩ = (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4618_0_0j0
  · exact n4618_0_0j1
  · exact n4618_0_0j2
  · exact n4618_0_0j3
  · exact n4618_0_0j4
  · exact n4618_0_0j5
  · exact n4618_0_0j6
  · exact n4618_0_0j7
  · exact n4618_0_0j8
  · exact n4618_0_0j9
  · exact n4618_0_0j10
private theorem n4619_0_0j0 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t0
private theorem n4619_0_0j1 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t1
private theorem n4619_0_0j2 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t2
private theorem n4619_0_0j3 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t3
private theorem n4619_0_0j5 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t5
private theorem n4619_0_0j6 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4619_0_0v (fun _ => activeSpan127) n4619_0_0t6
private theorem n4619_0_0j7 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t7
private theorem n4619_0_0j8 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t8
private theorem n4619_0_0j9 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4619_0_0v (by simp) n4619_0_0t9
private theorem n4619_0_0j4 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4619_valid endpointValue4620_valid endpointPass4619_4
private theorem n4619_0_0j10 : SpanFeatureComponent (atomOwner ⟨4619,by decide⟩) 127 (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) (⟨133779113,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4619_valid endpointValue4620_valid endpointPass4619_10
theorem atomReplay4619 : Numerics.SpanFeatureBounds (atomOwner ⟨4619,by decide⟩) (atomSpan ⟨4619,by decide⟩) (atomLeft ⟨4619,by decide⟩) (atomRight ⟨4619,by decide⟩) := by
  have hs : atomSpan ⟨4619,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4619,by decide⟩ = (⟨28895851207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4619,by decide⟩ = (⟨133779113,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4619_0_0j0
  · exact n4619_0_0j1
  · exact n4619_0_0j2
  · exact n4619_0_0j3
  · exact n4619_0_0j4
  · exact n4619_0_0j5
  · exact n4619_0_0j6
  · exact n4619_0_0j7
  · exact n4619_0_0j8
  · exact n4619_0_0j9
  · exact n4619_0_0j10
private theorem n4620_0_0j0 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t0
private theorem n4620_0_0j1 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t1
private theorem n4620_0_0j2 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t2
private theorem n4620_0_0j3 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t3
private theorem n4620_0_0j5 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t5
private theorem n4620_0_0j6 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4620_0_0v (fun _ => activeSpan127) n4620_0_0t6
private theorem n4620_0_0j7 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t7
private theorem n4620_0_0j8 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t8
private theorem n4620_0_0j9 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4620_0_0v (by simp) n4620_0_0t9
private theorem n4620_0_0j4 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4620_valid endpointValue4621_valid endpointPass4620_4
private theorem n4620_0_0j10 : SpanFeatureComponent (atomOwner ⟨4620,by decide⟩) 127 (⟨133779113,209715200,by decide,by decide⟩ : ℚ) (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4620_valid endpointValue4621_valid endpointPass4620_10
theorem atomReplay4620 : Numerics.SpanFeatureBounds (atomOwner ⟨4620,by decide⟩) (atomSpan ⟨4620,by decide⟩) (atomLeft ⟨4620,by decide⟩) (atomRight ⟨4620,by decide⟩) := by
  have hs : atomSpan ⟨4620,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4620,by decide⟩ = (⟨133779113,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4620,by decide⟩ = (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4620_0_0j0
  · exact n4620_0_0j1
  · exact n4620_0_0j2
  · exact n4620_0_0j3
  · exact n4620_0_0j4
  · exact n4620_0_0j5
  · exact n4620_0_0j6
  · exact n4620_0_0j7
  · exact n4620_0_0j8
  · exact n4620_0_0j9
  · exact n4620_0_0j10
private theorem n4621_0_0j0 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t0
private theorem n4621_0_0j1 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t1
private theorem n4621_0_0j2 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t2
private theorem n4621_0_0j3 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t3
private theorem n4621_0_0j5 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t5
private theorem n4621_0_0j6 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4621_0_0v (fun _ => activeSpan127) n4621_0_0t6
private theorem n4621_0_0j7 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t7
private theorem n4621_0_0j8 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t8
private theorem n4621_0_0j9 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4621_0_0v (by simp) n4621_0_0t9
private theorem n4621_0_0j4 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4621_valid endpointValue4622_valid endpointPass4621_4
private theorem n4621_0_0j10 : SpanFeatureComponent (atomOwner ⟨4621,by decide⟩) 127 (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) (⟨451518157,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4621_valid endpointValue4622_valid endpointPass4621_10
theorem atomReplay4621 : Numerics.SpanFeatureBounds (atomOwner ⟨4621,by decide⟩) (atomSpan ⟨4621,by decide⟩) (atomLeft ⟨4621,by decide⟩) (atomRight ⟨4621,by decide⟩) := by
  have hs : atomSpan ⟨4621,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4621,by decide⟩ = (⟨28896725357,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4621,by decide⟩ = (⟨451518157,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4621_0_0j0
  · exact n4621_0_0j1
  · exact n4621_0_0j2
  · exact n4621_0_0j3
  · exact n4621_0_0j4
  · exact n4621_0_0j5
  · exact n4621_0_0j6
  · exact n4621_0_0j7
  · exact n4621_0_0j8
  · exact n4621_0_0j9
  · exact n4621_0_0j10
private theorem n4622_0_0j0 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t0
private theorem n4622_0_0j1 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t1
private theorem n4622_0_0j2 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t2
private theorem n4622_0_0j3 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t3
private theorem n4622_0_0j5 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t5
private theorem n4622_0_0j6 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4622_0_0v (fun _ => activeSpan127) n4622_0_0t6
private theorem n4622_0_0j7 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t7
private theorem n4622_0_0j8 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t8
private theorem n4622_0_0j9 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4622_0_0v (by simp) n4622_0_0t9
private theorem n4622_0_0j4 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4622_valid endpointValue4623_valid endpointPass4622_4
private theorem n4622_0_0j10 : SpanFeatureComponent (atomOwner ⟨4622,by decide⟩) 127 (⟨451518157,707788800,by decide,by decide⟩ : ℚ) (⟨42811257,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4622_valid endpointValue4623_valid endpointPass4622_10
theorem atomReplay4622 : Numerics.SpanFeatureBounds (atomOwner ⟨4622,by decide⟩) (atomSpan ⟨4622,by decide⟩) (atomLeft ⟨4622,by decide⟩) (atomRight ⟨4622,by decide⟩) := by
  have hs : atomSpan ⟨4622,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4622,by decide⟩ = (⟨451518157,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4622,by decide⟩ = (⟨42811257,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4622_0_0j0
  · exact n4622_0_0j1
  · exact n4622_0_0j2
  · exact n4622_0_0j3
  · exact n4622_0_0j4
  · exact n4622_0_0j5
  · exact n4622_0_0j6
  · exact n4622_0_0j7
  · exact n4622_0_0j8
  · exact n4622_0_0j9
  · exact n4622_0_0j10
private theorem n4623_0_0j0 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t0
private theorem n4623_0_0j1 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t1
private theorem n4623_0_0j2 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t2
private theorem n4623_0_0j3 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t3
private theorem n4623_0_0j5 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t5
private theorem n4623_0_0j6 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4623_0_0v (fun _ => activeSpan127) n4623_0_0t6
private theorem n4623_0_0j7 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t7
private theorem n4623_0_0j8 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t8
private theorem n4623_0_0j9 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4623_0_0v (by simp) n4623_0_0t9
private theorem n4623_0_0j4 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4623_valid endpointValue4624_valid endpointPass4623_4
private theorem n4623_0_0j10 : SpanFeatureComponent (atomOwner ⟨4623,by decide⟩) 127 (⟨42811257,67108864,by decide,by decide⟩ : ℚ) (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4623_valid endpointValue4624_valid endpointPass4623_10
theorem atomReplay4623 : Numerics.SpanFeatureBounds (atomOwner ⟨4623,by decide⟩) (atomSpan ⟨4623,by decide⟩) (atomLeft ⟨4623,by decide⟩) (atomRight ⟨4623,by decide⟩) := by
  have hs : atomSpan ⟨4623,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4623,by decide⟩ = (⟨42811257,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4623,by decide⟩ = (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4623_0_0j0
  · exact n4623_0_0j1
  · exact n4623_0_0j2
  · exact n4623_0_0j3
  · exact n4623_0_0j4
  · exact n4623_0_0j5
  · exact n4623_0_0j6
  · exact n4623_0_0j7
  · exact n4623_0_0j8
  · exact n4623_0_0j9
  · exact n4623_0_0j10
private theorem n4624_0_0j0 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t0
private theorem n4624_0_0j1 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t1
private theorem n4624_0_0j2 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t2
private theorem n4624_0_0j3 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t3
private theorem n4624_0_0j5 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t5
private theorem n4624_0_0j6 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4624_0_0v (fun _ => activeSpan127) n4624_0_0t6
private theorem n4624_0_0j7 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t7
private theorem n4624_0_0j8 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t8
private theorem n4624_0_0j9 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4624_0_0v (by simp) n4624_0_0t9
private theorem n4624_0_0j4 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4624_valid endpointValue4625_valid endpointPass4624_4
private theorem n4624_0_0j10 : SpanFeatureComponent (atomOwner ⟨4624,by decide⟩) 127 (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4624_valid endpointValue4625_valid endpointPass4624_10
theorem atomReplay4624 : Numerics.SpanFeatureBounds (atomOwner ⟨4624,by decide⟩) (atomSpan ⟨4624,by decide⟩) (atomLeft ⟨4624,by decide⟩) (atomRight ⟨4624,by decide⟩) := by
  have hs : atomSpan ⟨4624,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4624,by decide⟩ = (⟨3612254329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4624,by decide⟩ = (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4624_0_0j0
  · exact n4624_0_0j1
  · exact n4624_0_0j2
  · exact n4624_0_0j3
  · exact n4624_0_0j4
  · exact n4624_0_0j5
  · exact n4624_0_0j6
  · exact n4624_0_0j7
  · exact n4624_0_0j8
  · exact n4624_0_0j9
  · exact n4624_0_0j10
private theorem n4625_0_0j0 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t0
private theorem n4625_0_0j1 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t1
private theorem n4625_0_0j2 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t2
private theorem n4625_0_0j3 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t3
private theorem n4625_0_0j5 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t5
private theorem n4625_0_0j6 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4625_0_0v (fun _ => activeSpan127) n4625_0_0t6
private theorem n4625_0_0j7 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t7
private theorem n4625_0_0j8 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t8
private theorem n4625_0_0j9 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4625_0_0v (by simp) n4625_0_0t9
private theorem n4625_0_0j4 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4625_valid endpointValue4626_valid endpointPass4625_4
private theorem n4625_0_0j10 : SpanFeatureComponent (atomOwner ⟨4625,by decide⟩) 127 (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) (⟨261311,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4625_valid endpointValue4626_valid endpointPass4625_10
theorem atomReplay4625 : Numerics.SpanFeatureBounds (atomOwner ⟨4625,by decide⟩) (atomSpan ⟨4625,by decide⟩) (atomLeft ⟨4625,by decide⟩) (atomRight ⟨4625,by decide⟩) := by
  have hs : atomSpan ⟨4625,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4625,by decide⟩ = (⟨28898470513,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4625,by decide⟩ = (⟨261311,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4625_0_0j0
  · exact n4625_0_0j1
  · exact n4625_0_0j2
  · exact n4625_0_0j3
  · exact n4625_0_0j4
  · exact n4625_0_0j5
  · exact n4625_0_0j6
  · exact n4625_0_0j7
  · exact n4625_0_0j8
  · exact n4625_0_0j9
  · exact n4625_0_0j10
private theorem n4626_0_0j0 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t0
private theorem n4626_0_0j1 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t1
private theorem n4626_0_0j2 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t2
private theorem n4626_0_0j3 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t3
private theorem n4626_0_0j5 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t5
private theorem n4626_0_0j6 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4626_0_0v (fun _ => activeSpan127) n4626_0_0t6
private theorem n4626_0_0j7 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t7
private theorem n4626_0_0j8 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t8
private theorem n4626_0_0j9 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4626_0_0v (by simp) n4626_0_0t9
private theorem n4626_0_0j4 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4626_valid endpointValue4627_valid endpointPass4626_4
private theorem n4626_0_0j10 : SpanFeatureComponent (atomOwner ⟨4626,by decide⟩) 127 (⟨261311,409600,by decide,by decide⟩ : ℚ) (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4626_valid endpointValue4627_valid endpointPass4626_10
theorem atomReplay4626 : Numerics.SpanFeatureBounds (atomOwner ⟨4626,by decide⟩) (atomSpan ⟨4626,by decide⟩) (atomLeft ⟨4626,by decide⟩) (atomRight ⟨4626,by decide⟩) := by
  have hs : atomSpan ⟨4626,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4626,by decide⟩ = (⟨261311,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4626,by decide⟩ = (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4626_0_0j0
  · exact n4626_0_0j1
  · exact n4626_0_0j2
  · exact n4626_0_0j3
  · exact n4626_0_0j4
  · exact n4626_0_0j5
  · exact n4626_0_0j6
  · exact n4626_0_0j7
  · exact n4626_0_0j8
  · exact n4626_0_0j9
  · exact n4626_0_0j10
private theorem n4627_0_0j0 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t0
private theorem n4627_0_0j1 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t1
private theorem n4627_0_0j2 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t2
private theorem n4627_0_0j3 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t3
private theorem n4627_0_0j5 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t5
private theorem n4627_0_0j6 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4627_0_0v (fun _ => activeSpan127) n4627_0_0t6
private theorem n4627_0_0j7 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t7
private theorem n4627_0_0j8 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t8
private theorem n4627_0_0j9 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4627_0_0v (by simp) n4627_0_0t9
private theorem n4627_0_0j4 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4627_valid endpointValue4628_valid endpointPass4627_4
private theorem n4627_0_0j10 : SpanFeatureComponent (atomOwner ⟨4627,by decide⟩) 127 (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4627_valid endpointValue4628_valid endpointPass4627_10
theorem atomReplay4627 : Numerics.SpanFeatureBounds (atomOwner ⟨4627,by decide⟩) (atomSpan ⟨4627,by decide⟩) (atomLeft ⟨4627,by decide⟩) (atomRight ⟨4627,by decide⟩) := by
  have hs : atomSpan ⟨4627,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4627,by decide⟩ = (⟨28899341423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4627,by decide⟩ = (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4627_0_0j0
  · exact n4627_0_0j1
  · exact n4627_0_0j2
  · exact n4627_0_0j3
  · exact n4627_0_0j4
  · exact n4627_0_0j5
  · exact n4627_0_0j6
  · exact n4627_0_0j7
  · exact n4627_0_0j8
  · exact n4627_0_0j9
  · exact n4627_0_0j10
private theorem n4628_0_0j0 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t0
private theorem n4628_0_0j1 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t1
private theorem n4628_0_0j2 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t2
private theorem n4628_0_0j3 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t3
private theorem n4628_0_0j5 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t5
private theorem n4628_0_0j6 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4628_0_0v (fun _ => activeSpan127) n4628_0_0t6
private theorem n4628_0_0j7 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t7
private theorem n4628_0_0j8 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t8
private theorem n4628_0_0j9 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4628_0_0v (by simp) n4628_0_0t9
private theorem n4628_0_0j4 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4628_valid endpointValue4629_valid endpointPass4628_4
private theorem n4628_0_0j10 : SpanFeatureComponent (atomOwner ⟨4628,by decide⟩) 127 (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4628_valid endpointValue4629_valid endpointPass4628_10
theorem atomReplay4628 : Numerics.SpanFeatureBounds (atomOwner ⟨4628,by decide⟩) (atomSpan ⟨4628,by decide⟩) (atomLeft ⟨4628,by decide⟩) (atomRight ⟨4628,by decide⟩) := by
  have hs : atomSpan ⟨4628,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4628,by decide⟩ = (⟨722494411,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4628,by decide⟩ = (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4628_0_0j0
  · exact n4628_0_0j1
  · exact n4628_0_0j2
  · exact n4628_0_0j3
  · exact n4628_0_0j4
  · exact n4628_0_0j5
  · exact n4628_0_0j6
  · exact n4628_0_0j7
  · exact n4628_0_0j8
  · exact n4628_0_0j9
  · exact n4628_0_0j10
private theorem n4629_0_0j0 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t0
private theorem n4629_0_0j1 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t1
private theorem n4629_0_0j2 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t2
private theorem n4629_0_0j3 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t3
private theorem n4629_0_0j5 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t5
private theorem n4629_0_0j6 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4629_0_0v (fun _ => activeSpan127) n4629_0_0t6
private theorem n4629_0_0j7 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t7
private theorem n4629_0_0j8 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t8
private theorem n4629_0_0j9 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4629_0_0v (by simp) n4629_0_0t9
private theorem n4629_0_0j4 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4629_valid endpointValue4630_valid endpointPass4629_4
private theorem n4629_0_0j10 : SpanFeatureComponent (atomOwner ⟨4629,by decide⟩) 127 (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) (⟨451572587,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4629_valid endpointValue4630_valid endpointPass4629_10
theorem atomReplay4629 : Numerics.SpanFeatureBounds (atomOwner ⟨4629,by decide⟩) (atomSpan ⟨4629,by decide⟩) (atomLeft ⟨4629,by decide⟩) (atomRight ⟨4629,by decide⟩) := by
  have hs : atomSpan ⟨4629,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4629,by decide⟩ = (⟨1070378191,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4629,by decide⟩ = (⟨451572587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4629_0_0j0
  · exact n4629_0_0j1
  · exact n4629_0_0j2
  · exact n4629_0_0j3
  · exact n4629_0_0j4
  · exact n4629_0_0j5
  · exact n4629_0_0j6
  · exact n4629_0_0j7
  · exact n4629_0_0j8
  · exact n4629_0_0j9
  · exact n4629_0_0j10
private theorem n4630_0_0j0 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t0
private theorem n4630_0_0j1 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t1
private theorem n4630_0_0j2 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t2
private theorem n4630_0_0j3 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t3
private theorem n4630_0_0j5 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t5
private theorem n4630_0_0j6 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4630_0_0v (fun _ => activeSpan127) n4630_0_0t6
private theorem n4630_0_0j7 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t7
private theorem n4630_0_0j8 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t8
private theorem n4630_0_0j9 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4630_0_0v (by simp) n4630_0_0t9
private theorem n4630_0_0j4 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4630_valid endpointValue4631_valid endpointPass4630_4
private theorem n4630_0_0j10 : SpanFeatureComponent (atomOwner ⟨4630,by decide⟩) 127 (⟨451572587,707788800,by decide,by decide⟩ : ℚ) (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4630_valid endpointValue4631_valid endpointPass4630_10
theorem atomReplay4630 : Numerics.SpanFeatureBounds (atomOwner ⟨4630,by decide⟩) (atomSpan ⟨4630,by decide⟩) (atomLeft ⟨4630,by decide⟩) (atomRight ⟨4630,by decide⟩) := by
  have hs : atomSpan ⟨4630,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4630,by decide⟩ = (⟨451572587,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4630,by decide⟩ = (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4630_0_0j0
  · exact n4630_0_0j1
  · exact n4630_0_0j2
  · exact n4630_0_0j3
  · exact n4630_0_0j4
  · exact n4630_0_0j5
  · exact n4630_0_0j6
  · exact n4630_0_0j7
  · exact n4630_0_0j8
  · exact n4630_0_0j9
  · exact n4630_0_0j10
private theorem n4631_0_0j0 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t0
private theorem n4631_0_0j1 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t1
private theorem n4631_0_0j2 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t2
private theorem n4631_0_0j3 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t3
private theorem n4631_0_0j5 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t5
private theorem n4631_0_0j6 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4631_0_0v (fun _ => activeSpan127) n4631_0_0t6
private theorem n4631_0_0j7 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t7
private theorem n4631_0_0j8 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t8
private theorem n4631_0_0j9 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4631_0_0v (by simp) n4631_0_0t9
private theorem n4631_0_0j4 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4631_valid endpointValue4632_valid endpointPass4631_4
private theorem n4631_0_0j10 : SpanFeatureComponent (atomOwner ⟨4631,by decide⟩) 127 (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) (⟨133803303,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4631_valid endpointValue4632_valid endpointPass4631_10
theorem atomReplay4631 : Numerics.SpanFeatureBounds (atomOwner ⟨4631,by decide⟩) (atomSpan ⟨4631,by decide⟩) (atomLeft ⟨4631,by decide⟩) (atomRight ⟨4631,by decide⟩) := by
  have hs : atomSpan ⟨4631,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4631,by decide⟩ = (⟨28901079667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4631,by decide⟩ = (⟨133803303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4631_0_0j0
  · exact n4631_0_0j1
  · exact n4631_0_0j2
  · exact n4631_0_0j3
  · exact n4631_0_0j4
  · exact n4631_0_0j5
  · exact n4631_0_0j6
  · exact n4631_0_0j7
  · exact n4631_0_0j8
  · exact n4631_0_0j9
  · exact n4631_0_0j10
private theorem n4632_0_0j0 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t0
private theorem n4632_0_0j1 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t1
private theorem n4632_0_0j2 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t2
private theorem n4632_0_0j3 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t3
private theorem n4632_0_0j5 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t5
private theorem n4632_0_0j6 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4632_0_0v (fun _ => activeSpan127) n4632_0_0t6
private theorem n4632_0_0j7 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t7
private theorem n4632_0_0j8 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t8
private theorem n4632_0_0j9 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4632_0_0v (by simp) n4632_0_0t9
private theorem n4632_0_0j4 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4632_valid endpointValue4633_valid endpointPass4632_4
private theorem n4632_0_0j10 : SpanFeatureComponent (atomOwner ⟨4632,by decide⟩) 127 (⟨133803303,209715200,by decide,by decide⟩ : ℚ) (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4632_valid endpointValue4633_valid endpointPass4632_10
theorem atomReplay4632 : Numerics.SpanFeatureBounds (atomOwner ⟨4632,by decide⟩) (atomSpan ⟨4632,by decide⟩) (atomLeft ⟨4632,by decide⟩) (atomRight ⟨4632,by decide⟩) := by
  have hs : atomSpan ⟨4632,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4632,by decide⟩ = (⟨133803303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4632,by decide⟩ = (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4632_0_0j0
  · exact n4632_0_0j1
  · exact n4632_0_0j2
  · exact n4632_0_0j3
  · exact n4632_0_0j4
  · exact n4632_0_0j5
  · exact n4632_0_0j6
  · exact n4632_0_0j7
  · exact n4632_0_0j8
  · exact n4632_0_0j9
  · exact n4632_0_0j10
private theorem n4633_0_0j0 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t0
private theorem n4633_0_0j1 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t1
private theorem n4633_0_0j2 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t2
private theorem n4633_0_0j3 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t3
private theorem n4633_0_0j5 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t5
private theorem n4633_0_0j6 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4633_0_0v (fun _ => activeSpan127) n4633_0_0t6
private theorem n4633_0_0j7 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t7
private theorem n4633_0_0j8 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t8
private theorem n4633_0_0j9 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4633_0_0v (by simp) n4633_0_0t9
private theorem n4633_0_0j4 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4633_valid endpointValue4634_valid endpointPass4633_4
private theorem n4633_0_0j10 : SpanFeatureComponent (atomOwner ⟨4633,by decide⟩) 127 (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) (⟨56449961,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4633_valid endpointValue4634_valid endpointPass4633_10
theorem atomReplay4633 : Numerics.SpanFeatureBounds (atomOwner ⟨4633,by decide⟩) (atomSpan ⟨4633,by decide⟩) (atomLeft ⟨4633,by decide⟩) (atomRight ⟨4633,by decide⟩) := by
  have hs : atomSpan ⟨4633,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4633,by decide⟩ = (⟨5780389381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4633,by decide⟩ = (⟨56449961,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4633_0_0j0
  · exact n4633_0_0j1
  · exact n4633_0_0j2
  · exact n4633_0_0j3
  · exact n4633_0_0j4
  · exact n4633_0_0j5
  · exact n4633_0_0j6
  · exact n4633_0_0j7
  · exact n4633_0_0j8
  · exact n4633_0_0j9
  · exact n4633_0_0j10
private theorem n4634_0_0j0 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t0
private theorem n4634_0_0j1 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t1
private theorem n4634_0_0j2 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t2
private theorem n4634_0_0j3 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t3
private theorem n4634_0_0j5 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t5
private theorem n4634_0_0j6 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4634_0_0v (fun _ => activeSpan127) n4634_0_0t6
private theorem n4634_0_0j7 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t7
private theorem n4634_0_0j8 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t8
private theorem n4634_0_0j9 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4634_0_0v (by simp) n4634_0_0t9
private theorem n4634_0_0j4 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4634_valid endpointValue4635_valid endpointPass4634_4
private theorem n4634_0_0j10 : SpanFeatureComponent (atomOwner ⟨4634,by decide⟩) 127 (⟨56449961,88473600,by decide,by decide⟩ : ℚ) (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4634_valid endpointValue4635_valid endpointPass4634_10
theorem atomReplay4634 : Numerics.SpanFeatureBounds (atomOwner ⟨4634,by decide⟩) (atomSpan ⟨4634,by decide⟩) (atomLeft ⟨4634,by decide⟩) (atomRight ⟨4634,by decide⟩) := by
  have hs : atomSpan ⟨4634,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4634,by decide⟩ = (⟨56449961,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4634,by decide⟩ = (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4634_0_0j0
  · exact n4634_0_0j1
  · exact n4634_0_0j2
  · exact n4634_0_0j3
  · exact n4634_0_0j4
  · exact n4634_0_0j5
  · exact n4634_0_0j6
  · exact n4634_0_0j7
  · exact n4634_0_0j8
  · exact n4634_0_0j9
  · exact n4634_0_0j10
private theorem n4635_0_0j0 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t0
private theorem n4635_0_0j1 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t1
private theorem n4635_0_0j2 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t2
private theorem n4635_0_0j3 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t3
private theorem n4635_0_0j5 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t5
private theorem n4635_0_0j6 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4635_0_0v (fun _ => activeSpan127) n4635_0_0t6
private theorem n4635_0_0j7 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t7
private theorem n4635_0_0j8 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t8
private theorem n4635_0_0j9 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4635_0_0v (by simp) n4635_0_0t9
private theorem n4635_0_0j4 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4635_valid endpointValue4636_valid endpointPass4635_4
private theorem n4635_0_0j10 : SpanFeatureComponent (atomOwner ⟨4635,by decide⟩) 127 (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4635_valid endpointValue4636_valid endpointPass4635_10
theorem atomReplay4635 : Numerics.SpanFeatureBounds (atomOwner ⟨4635,by decide⟩) (atomSpan ⟨4635,by decide⟩) (atomLeft ⟨4635,by decide⟩) (atomRight ⟨4635,by decide⟩) := by
  have hs : atomSpan ⟨4635,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4635,by decide⟩ = (⟨1070474549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4635,by decide⟩ = (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4635_0_0j0
  · exact n4635_0_0j1
  · exact n4635_0_0j2
  · exact n4635_0_0j3
  · exact n4635_0_0j4
  · exact n4635_0_0j5
  · exact n4635_0_0j6
  · exact n4635_0_0j7
  · exact n4635_0_0j8
  · exact n4635_0_0j9
  · exact n4635_0_0j10
private theorem n4636_0_0j0 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t0
private theorem n4636_0_0j1 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t1
private theorem n4636_0_0j2 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t2
private theorem n4636_0_0j3 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t3
private theorem n4636_0_0j5 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t5
private theorem n4636_0_0j6 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4636_0_0v (fun _ => activeSpan127) n4636_0_0t6
private theorem n4636_0_0j7 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t7
private theorem n4636_0_0j8 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t8
private theorem n4636_0_0j9 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4636_0_0v (by simp) n4636_0_0t9
private theorem n4636_0_0j4 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4636_valid endpointValue4637_valid endpointPass4636_4
private theorem n4636_0_0j10 : SpanFeatureComponent (atomOwner ⟨4636,by decide⟩) 127 (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4636_valid endpointValue4637_valid endpointPass4636_10
theorem atomReplay4636 : Numerics.SpanFeatureBounds (atomOwner ⟨4636,by decide⟩) (atomSpan ⟨4636,by decide⟩) (atomLeft ⟨4636,by decide⟩) (atomRight ⟨4636,by decide⟩) := by
  have hs : atomSpan ⟨4636,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4636,by decide⟩ = (⟨3612905659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4636,by decide⟩ = (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4636_0_0j0
  · exact n4636_0_0j1
  · exact n4636_0_0j2
  · exact n4636_0_0j3
  · exact n4636_0_0j4
  · exact n4636_0_0j5
  · exact n4636_0_0j6
  · exact n4636_0_0j7
  · exact n4636_0_0j8
  · exact n4636_0_0j9
  · exact n4636_0_0j10
private theorem n4637_0_0j0 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t0
private theorem n4637_0_0j1 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t1
private theorem n4637_0_0j2 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t2
private theorem n4637_0_0j3 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t3
private theorem n4637_0_0j5 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t5
private theorem n4637_0_0j6 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4637_0_0v (fun _ => activeSpan127) n4637_0_0t6
private theorem n4637_0_0j7 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t7
private theorem n4637_0_0j8 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t8
private theorem n4637_0_0j9 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4637_0_0v (by simp) n4637_0_0t9
private theorem n4637_0_0j4 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4637_valid endpointValue4638_valid endpointPass4637_4
private theorem n4637_0_0j10 : SpanFeatureComponent (atomOwner ⟨4637,by decide⟩) 127 (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) (⟨3345383,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4637_valid endpointValue4638_valid endpointPass4637_10
theorem atomReplay4637 : Numerics.SpanFeatureBounds (atomOwner ⟨4637,by decide⟩) (atomSpan ⟨4637,by decide⟩) (atomLeft ⟨4637,by decide⟩) (atomRight ⟨4637,by decide⟩) := by
  have hs : atomSpan ⟨4637,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4637,by decide⟩ = (⟨28903677373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4637,by decide⟩ = (⟨3345383,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4637_0_0j0
  · exact n4637_0_0j1
  · exact n4637_0_0j2
  · exact n4637_0_0j3
  · exact n4637_0_0j4
  · exact n4637_0_0j5
  · exact n4637_0_0j6
  · exact n4637_0_0j7
  · exact n4637_0_0j8
  · exact n4637_0_0j9
  · exact n4637_0_0j10
private theorem n4638_0_0j0 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t0
private theorem n4638_0_0j1 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t1
private theorem n4638_0_0j2 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t2
private theorem n4638_0_0j3 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t3
private theorem n4638_0_0j5 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t5
private theorem n4638_0_0j6 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4638_0_0v (fun _ => activeSpan127) n4638_0_0t6
private theorem n4638_0_0j7 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t7
private theorem n4638_0_0j8 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t8
private theorem n4638_0_0j9 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4638_0_0v (by simp) n4638_0_0t9
private theorem n4638_0_0j4 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4638_valid endpointValue4639_valid endpointPass4638_4
private theorem n4638_0_0j10 : SpanFeatureComponent (atomOwner ⟨4638,by decide⟩) 127 (⟨3345383,5242880,by decide,by decide⟩ : ℚ) (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4638_valid endpointValue4639_valid endpointPass4638_10
theorem atomReplay4638 : Numerics.SpanFeatureBounds (atomOwner ⟨4638,by decide⟩) (atomSpan ⟨4638,by decide⟩) (atomLeft ⟨4638,by decide⟩) (atomRight ⟨4638,by decide⟩) := by
  have hs : atomSpan ⟨4638,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4638,by decide⟩ = (⟨3345383,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4638,by decide⟩ = (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4638_0_0j0
  · exact n4638_0_0j1
  · exact n4638_0_0j2
  · exact n4638_0_0j3
  · exact n4638_0_0j4
  · exact n4638_0_0j5
  · exact n4638_0_0j6
  · exact n4638_0_0j7
  · exact n4638_0_0j8
  · exact n4638_0_0j9
  · exact n4638_0_0j10
private theorem n4639_0_0j0 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t0
private theorem n4639_0_0j1 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t1
private theorem n4639_0_0j2 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t2
private theorem n4639_0_0j3 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t3
private theorem n4639_0_0j5 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t5
private theorem n4639_0_0j6 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4639_0_0v (fun _ => activeSpan127) n4639_0_0t6
private theorem n4639_0_0j7 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t7
private theorem n4639_0_0j8 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t8
private theorem n4639_0_0j9 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4639_0_0v (by simp) n4639_0_0t9
private theorem n4639_0_0j4 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4639_valid endpointValue4640_valid endpointPass4639_4
private theorem n4639_0_0j10 : SpanFeatureComponent (atomOwner ⟨4639,by decide⟩) 127 (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4639_valid endpointValue4640_valid endpointPass4639_10
theorem atomReplay4639 : Numerics.SpanFeatureBounds (atomOwner ⟨4639,by decide⟩) (atomSpan ⟨4639,by decide⟩) (atomLeft ⟨4639,by decide⟩) (atomRight ⟨4639,by decide⟩) := by
  have hs : atomSpan ⟨4639,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4639,by decide⟩ = (⟨28904540507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4639,by decide⟩ = (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4639_0_0j0
  · exact n4639_0_0j1
  · exact n4639_0_0j2
  · exact n4639_0_0j3
  · exact n4639_0_0j4
  · exact n4639_0_0j5
  · exact n4639_0_0j6
  · exact n4639_0_0j7
  · exact n4639_0_0j8
  · exact n4639_0_0j9
  · exact n4639_0_0j10

theorem replayPart144 : CoversIndices AtomReplayed 4608 4640 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4608 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4608
  · intro h
    exact atomReplay4609
  · intro h
    exact atomReplay4610
  · intro h
    exact atomReplay4611
  · intro h
    exact atomReplay4612
  · intro h
    exact atomReplay4613
  · intro h
    exact atomReplay4614
  · intro h
    exact atomReplay4615
  · intro h
    exact atomReplay4616
  · intro h
    exact atomReplay4617
  · intro h
    exact atomReplay4618
  · intro h
    exact atomReplay4619
  · intro h
    exact atomReplay4620
  · intro h
    exact atomReplay4621
  · intro h
    exact atomReplay4622
  · intro h
    exact atomReplay4623
  · intro h
    exact atomReplay4624
  · intro h
    exact atomReplay4625
  · intro h
    exact atomReplay4626
  · intro h
    exact atomReplay4627
  · intro h
    exact atomReplay4628
  · intro h
    exact atomReplay4629
  · intro h
    exact atomReplay4630
  · intro h
    exact atomReplay4631
  · intro h
    exact atomReplay4632
  · intro h
    exact atomReplay4633
  · intro h
    exact atomReplay4634
  · intro h
    exact atomReplay4635
  · intro h
    exact atomReplay4636
  · intro h
    exact atomReplay4637
  · intro h
    exact atomReplay4638
  · intro h
    exact atomReplay4639
end Frankl.CertificateFeature
