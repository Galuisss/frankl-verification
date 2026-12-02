import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part025
import Frankl.CertificateFeatureReplay.Part023
import Frankl.CertificateActiveSets.Part014
import Frankl.CertificateActiveSets.Part015
import Frankl.CertificateActiveSets.Part016
import Frankl.CertificateActiveSets.Part017
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part008
import Frankl.CertificateDerivativeRegions.Part009
import Frankl.CertificateDerivativeRegions.Part035
import Frankl.CertificateDerivativeRegions.Part036
import Frankl.CertificateDerivativeRegions.Part037
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n800_0_0j0 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t0
private theorem n800_0_0j1 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t1
private theorem n800_0_0j2 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t2
private theorem n800_0_0j3 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t3
private theorem n800_0_0j6 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes58) n800_0_0v (fun _ => activeSpan58) n800_0_0t6
private theorem n800_0_0j7 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t7
private theorem n800_0_0j8 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t8
private theorem n800_0_0j9 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_0_0v (by simp) n800_0_0t9
private theorem n800_3_0j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨406387,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_3_0v (by simp) n800_3_0t5
private theorem n800_3_1j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨406387,1382400,by decide,by decide⟩ : ℚ) (⟨1883,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_3_1v (by simp) n800_3_1t5
private theorem n800_2_0j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨1883,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n800_3_0j5 n800_3_1j5
private theorem n800_2_1j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨1883,6400,by decide,by decide⟩ : ℚ) (⟨1591,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_2_1v (by simp) n800_2_1t5
private theorem n800_1_0j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨1591,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n800_2_0j5 n800_2_1j5
private theorem n800_1_1j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨1591,5400,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n800_1_1v (by simp) n800_1_1t5
private theorem n800_0_0j5 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n800_1_0j5 n800_1_1j5
private theorem n800_0_0j4 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion65.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue800_valid endpointValue801_valid endpointPass800_4
private theorem n800_0_0j10 : SpanFeatureComponent (atomOwner ⟨800,by decide⟩) 58 (⟨793,2700,by decide,by decide⟩ : ℚ) (⟨59,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion285.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue800_valid endpointValue801_valid endpointPass800_10
theorem atomReplay800 : Numerics.SpanFeatureBounds (atomOwner ⟨800,by decide⟩) (atomSpan ⟨800,by decide⟩) (atomLeft ⟨800,by decide⟩) (atomRight ⟨800,by decide⟩) := by
  have hs : atomSpan ⟨800,by decide⟩ = 58 := by decide +kernel
  have hl : atomLeft ⟨800,by decide⟩ = (⟨793,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨800,by decide⟩ = (⟨59,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n800_0_0j0
  · exact n800_0_0j1
  · exact n800_0_0j2
  · exact n800_0_0j3
  · exact n800_0_0j4
  · exact n800_0_0j5
  · exact n800_0_0j6
  · exact n800_0_0j7
  · exact n800_0_0j8
  · exact n800_0_0j9
  · exact n800_0_0j10
private theorem n801_0_0j0 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t0
private theorem n801_0_0j1 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t1
private theorem n801_0_0j2 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t2
private theorem n801_0_0j3 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t3
private theorem n801_0_0j5 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t5
private theorem n801_0_0j6 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes59) n801_0_0v (fun _ => activeSpan59) n801_0_0t6
private theorem n801_0_0j7 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t7
private theorem n801_0_0j8 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t8
private theorem n801_0_0j9 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n801_0_0v (by simp) n801_0_0t9
private theorem n801_0_0j4 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion66.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue801_valid endpointValue802_valid endpointPass801_4
private theorem n801_0_0j10 : SpanFeatureComponent (atomOwner ⟨801,by decide⟩) 59 (⟨59,200,by decide,by decide⟩ : ℚ) (⟨8,27,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion286.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue801_valid endpointValue802_valid endpointPass801_10
theorem atomReplay801 : Numerics.SpanFeatureBounds (atomOwner ⟨801,by decide⟩) (atomSpan ⟨801,by decide⟩) (atomLeft ⟨801,by decide⟩) (atomRight ⟨801,by decide⟩) := by
  have hs : atomSpan ⟨801,by decide⟩ = 59 := by decide +kernel
  have hl : atomLeft ⟨801,by decide⟩ = (⟨59,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨801,by decide⟩ = (⟨8,27,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n801_0_0j0
  · exact n801_0_0j1
  · exact n801_0_0j2
  · exact n801_0_0j3
  · exact n801_0_0j4
  · exact n801_0_0j5
  · exact n801_0_0j6
  · exact n801_0_0j7
  · exact n801_0_0j8
  · exact n801_0_0j9
  · exact n801_0_0j10
private theorem n802_0_0j0 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t0
private theorem n802_0_0j1 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t1
private theorem n802_0_0j2 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t2
private theorem n802_0_0j3 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t3
private theorem n802_0_0j7 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t7
private theorem n802_0_0j8 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t8
private theorem n802_0_0j9 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_0_0v (by simp) n802_0_0t9
private theorem n802_2_0j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨119,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes59) n802_2_0v (fun _ => activeSpan59) n802_2_0t6
private theorem n802_4_0j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3037,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_4_0v (by simp) n802_4_0t5
private theorem n802_4_1j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨3037,10240,by decide,by decide⟩ : ℚ) (⟨51301,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_4_1v (by simp) n802_4_1t5
private theorem n802_3_0j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨51301,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n802_4_0j5 n802_4_1j5
private theorem n802_3_1j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨51301,172800,by decide,by decide⟩ : ℚ) (⟨119,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_3_1v (by simp) n802_3_1t5
private theorem n802_2_0j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨119,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n802_3_0j5 n802_3_1j5
private theorem n802_2_1j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨119,400,by decide,by decide⟩ : ℚ) (⟨1613,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_2_1v (by simp) n802_2_1t5
private theorem n802_2_1j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨119,400,by decide,by decide⟩ : ℚ) (⟨1613,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes59) n802_2_1v (fun _ => activeSpan59) n802_2_1t6
private theorem n802_1_0j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨1613,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n802_2_0j5 n802_2_1j5
private theorem n802_1_0j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨1613,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n802_2_0j6 n802_2_1j6
private theorem n802_1_1j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨1613,5400,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n802_1_1v (by simp) n802_1_1t5
private theorem n802_2_2j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨1613,5400,by decide,by decide⟩ : ℚ) (⟨809,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes59) n802_2_2v (fun _ => activeSpan59) n802_2_2t6
private theorem n802_2_3j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨809,2700,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes59) n802_2_3v (fun _ => activeSpan59) n802_2_3t6
private theorem n802_1_1j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨1613,5400,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n802_2_2j6 n802_2_3j6
private theorem n802_0_0j5 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n802_1_0j5 n802_1_1j5
private theorem n802_0_0j6 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n802_1_0j6 n802_1_1j6
private theorem n802_0_0j4 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion66.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue802_valid endpointValue803_valid endpointPass802_4
private theorem n802_0_0j10 : SpanFeatureComponent (atomOwner ⟨802,by decide⟩) 59 (⟨8,27,by decide,by decide⟩ : ℚ) (⟨3,10,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion286.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue802_valid endpointValue803_valid endpointPass802_10
theorem atomReplay802 : Numerics.SpanFeatureBounds (atomOwner ⟨802,by decide⟩) (atomSpan ⟨802,by decide⟩) (atomLeft ⟨802,by decide⟩) (atomRight ⟨802,by decide⟩) := by
  have hs : atomSpan ⟨802,by decide⟩ = 59 := by decide +kernel
  have hl : atomLeft ⟨802,by decide⟩ = (⟨8,27,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨802,by decide⟩ = (⟨3,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n802_0_0j0
  · exact n802_0_0j1
  · exact n802_0_0j2
  · exact n802_0_0j3
  · exact n802_0_0j4
  · exact n802_0_0j5
  · exact n802_0_0j6
  · exact n802_0_0j7
  · exact n802_0_0j8
  · exact n802_0_0j9
  · exact n802_0_0j10
private theorem n803_0_0j0 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t0
private theorem n803_0_0j1 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t1
private theorem n803_0_0j2 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t2
private theorem n803_0_0j3 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t3
private theorem n803_0_0j7 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t7
private theorem n803_0_0j8 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t8
private theorem n803_0_0j9 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_0_0v (by simp) n803_0_0t9
private theorem n803_2_0j5 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨811,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_2_0v (by simp) n803_2_0t5
private theorem n803_3_0j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨51857,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes60) n803_3_0v (fun _ => activeSpan60) n803_3_0t6
private theorem n803_3_1j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨51857,172800,by decide,by decide⟩ : ℚ) (⟨811,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes60) n803_3_1v (fun _ => activeSpan60) n803_3_1t6
private theorem n803_2_0j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨811,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n803_3_0j6 n803_3_1j6
private theorem n803_2_1j5 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨811,2700,by decide,by decide⟩ : ℚ) (⟨1627,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_2_1v (by simp) n803_2_1t5
private theorem n803_2_1j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨811,2700,by decide,by decide⟩ : ℚ) (⟨1627,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes60) n803_2_1v (fun _ => activeSpan60) n803_2_1t6
private theorem n803_1_0j5 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨1627,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n803_2_0j5 n803_2_1j5
private theorem n803_1_0j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨1627,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n803_2_0j6 n803_2_1j6
private theorem n803_1_1j5 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨1627,5400,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n803_1_1v (by simp) n803_1_1t5
private theorem n803_1_1j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨1627,5400,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes60) n803_1_1v (fun _ => activeSpan60) n803_1_1t6
private theorem n803_0_0j5 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n803_1_0j5 n803_1_1j5
private theorem n803_0_0j6 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n803_1_0j6 n803_1_1j6
private theorem n803_0_0j4 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion67.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue803_valid endpointValue804_valid endpointPass803_4
private theorem n803_0_0j10 : SpanFeatureComponent (atomOwner ⟨803,by decide⟩) 60 (⟨3,10,by decide,by decide⟩ : ℚ) (⟨41,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion287.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue803_valid endpointValue804_valid endpointPass803_10
theorem atomReplay803 : Numerics.SpanFeatureBounds (atomOwner ⟨803,by decide⟩) (atomSpan ⟨803,by decide⟩) (atomLeft ⟨803,by decide⟩) (atomRight ⟨803,by decide⟩) := by
  have hs : atomSpan ⟨803,by decide⟩ = 60 := by decide +kernel
  have hl : atomLeft ⟨803,by decide⟩ = (⟨3,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨803,by decide⟩ = (⟨41,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n803_0_0j0
  · exact n803_0_0j1
  · exact n803_0_0j2
  · exact n803_0_0j3
  · exact n803_0_0j4
  · exact n803_0_0j5
  · exact n803_0_0j6
  · exact n803_0_0j7
  · exact n803_0_0j8
  · exact n803_0_0j9
  · exact n803_0_0j10
private theorem n804_0_0j0 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t0
private theorem n804_0_0j1 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t1
private theorem n804_0_0j2 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t2
private theorem n804_0_0j3 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t3
private theorem n804_0_0j6 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes60) n804_0_0v (fun _ => activeSpan60) n804_0_0t6
private theorem n804_0_0j7 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t7
private theorem n804_0_0j8 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t8
private theorem n804_0_0j9 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_0_0v (by simp) n804_0_0t9
private theorem n804_2_0j5 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨1947,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_2_0v (by simp) n804_2_0t5
private theorem n804_2_1j5 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨1947,6400,by decide,by decide⟩ : ℚ) (⟨329,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_2_1v (by simp) n804_2_1t5
private theorem n804_1_0j5 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨329,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n804_2_0j5 n804_2_1j5
private theorem n804_1_1j5 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨329,1080,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n804_1_1v (by simp) n804_1_1t5
private theorem n804_0_0j5 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n804_1_0j5 n804_1_1j5
private theorem n804_0_0j4 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion67.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue804_valid endpointValue805_valid endpointPass804_4
private theorem n804_0_0j10 : SpanFeatureComponent (atomOwner ⟨804,by decide⟩) 60 (⟨41,135,by decide,by decide⟩ : ℚ) (⟨61,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion287.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue804_valid endpointValue805_valid endpointPass804_10
theorem atomReplay804 : Numerics.SpanFeatureBounds (atomOwner ⟨804,by decide⟩) (atomSpan ⟨804,by decide⟩) (atomLeft ⟨804,by decide⟩) (atomRight ⟨804,by decide⟩) := by
  have hs : atomSpan ⟨804,by decide⟩ = 60 := by decide +kernel
  have hl : atomLeft ⟨804,by decide⟩ = (⟨41,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨804,by decide⟩ = (⟨61,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n804_0_0j0
  · exact n804_0_0j1
  · exact n804_0_0j2
  · exact n804_0_0j3
  · exact n804_0_0j4
  · exact n804_0_0j5
  · exact n804_0_0j6
  · exact n804_0_0j7
  · exact n804_0_0j8
  · exact n804_0_0j9
  · exact n804_0_0j10
private theorem n805_0_0j0 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t0
private theorem n805_0_0j1 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t1
private theorem n805_0_0j2 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t2
private theorem n805_0_0j3 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t3
private theorem n805_0_0j5 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t5
private theorem n805_0_0j6 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes61) n805_0_0v (fun _ => activeSpan61) n805_0_0t6
private theorem n805_0_0j7 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t7
private theorem n805_0_0j8 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t8
private theorem n805_0_0j9 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n805_0_0v (by simp) n805_0_0t9
private theorem n805_0_0j4 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion68.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue805_valid endpointValue806_valid endpointPass805_4
private theorem n805_0_0j10 : SpanFeatureComponent (atomOwner ⟨805,by decide⟩) 61 (⟨61,200,by decide,by decide⟩ : ℚ) (⟨827,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion288.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue805_valid endpointValue806_valid endpointPass805_10
theorem atomReplay805 : Numerics.SpanFeatureBounds (atomOwner ⟨805,by decide⟩) (atomSpan ⟨805,by decide⟩) (atomLeft ⟨805,by decide⟩) (atomRight ⟨805,by decide⟩) := by
  have hs : atomSpan ⟨805,by decide⟩ = 61 := by decide +kernel
  have hl : atomLeft ⟨805,by decide⟩ = (⟨61,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨805,by decide⟩ = (⟨827,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n805_0_0j0
  · exact n805_0_0j1
  · exact n805_0_0j2
  · exact n805_0_0j3
  · exact n805_0_0j4
  · exact n805_0_0j5
  · exact n805_0_0j6
  · exact n805_0_0j7
  · exact n805_0_0j8
  · exact n805_0_0j9
  · exact n805_0_0j10
private theorem n806_0_0j0 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t0
private theorem n806_0_0j1 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t1
private theorem n806_0_0j2 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t2
private theorem n806_0_0j3 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t3
private theorem n806_0_0j7 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t7
private theorem n806_0_0j8 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t8
private theorem n806_0_0j9 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_0_0v (by simp) n806_0_0t9
private theorem n806_2_0j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨123,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes61) n806_2_0v (fun _ => activeSpan61) n806_2_0t6
private theorem n806_3_0j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨53029,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_3_0v (by simp) n806_3_0t5
private theorem n806_3_1j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨53029,172800,by decide,by decide⟩ : ℚ) (⟨123,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_3_1v (by simp) n806_3_1t5
private theorem n806_2_0j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨123,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n806_3_0j5 n806_3_1j5
private theorem n806_2_1j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨123,400,by decide,by decide⟩ : ℚ) (⟨1667,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_2_1v (by simp) n806_2_1t5
private theorem n806_2_1j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨123,400,by decide,by decide⟩ : ℚ) (⟨1667,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes61) n806_2_1v (fun _ => activeSpan61) n806_2_1t6
private theorem n806_1_0j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨1667,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n806_2_0j5 n806_2_1j5
private theorem n806_1_0j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨1667,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n806_2_0j6 n806_2_1j6
private theorem n806_1_1j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨1667,5400,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n806_1_1v (by simp) n806_1_1t5
private theorem n806_2_2j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨1667,5400,by decide,by decide⟩ : ℚ) (⟨209,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes61) n806_2_2v (fun _ => activeSpan61) n806_2_2t6
private theorem n806_2_3j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨209,675,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes61) n806_2_3v (fun _ => activeSpan61) n806_2_3t6
private theorem n806_1_1j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨1667,5400,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n806_2_2j6 n806_2_3j6
private theorem n806_0_0j5 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n806_1_0j5 n806_1_1j5
private theorem n806_0_0j6 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n806_1_0j6 n806_1_1j6
private theorem n806_0_0j4 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion68.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue806_valid endpointValue807_valid endpointPass806_4
private theorem n806_0_0j10 : SpanFeatureComponent (atomOwner ⟨806,by decide⟩) 61 (⟨827,2700,by decide,by decide⟩ : ℚ) (⟨31,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion288.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue806_valid endpointValue807_valid endpointPass806_10
theorem atomReplay806 : Numerics.SpanFeatureBounds (atomOwner ⟨806,by decide⟩) (atomSpan ⟨806,by decide⟩) (atomLeft ⟨806,by decide⟩) (atomRight ⟨806,by decide⟩) := by
  have hs : atomSpan ⟨806,by decide⟩ = 61 := by decide +kernel
  have hl : atomLeft ⟨806,by decide⟩ = (⟨827,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨806,by decide⟩ = (⟨31,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n806_0_0j0
  · exact n806_0_0j1
  · exact n806_0_0j2
  · exact n806_0_0j3
  · exact n806_0_0j4
  · exact n806_0_0j5
  · exact n806_0_0j6
  · exact n806_0_0j7
  · exact n806_0_0j8
  · exact n806_0_0j9
  · exact n806_0_0j10
private theorem n807_0_0j0 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t0
private theorem n807_0_0j1 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t1
private theorem n807_0_0j2 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t2
private theorem n807_0_0j3 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t3
private theorem n807_0_0j7 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t7
private theorem n807_0_0j8 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t8
private theorem n807_0_0j9 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_0_0v (by simp) n807_0_0t9
private theorem n807_2_0j5 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨419,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_2_0v (by simp) n807_2_0t5
private theorem n807_3_0j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨10717,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes62) n807_3_0v (fun _ => activeSpan62) n807_3_0t6
private theorem n807_3_1j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨10717,34560,by decide,by decide⟩ : ℚ) (⟨419,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes62) n807_3_1v (fun _ => activeSpan62) n807_3_1t6
private theorem n807_2_0j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨419,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n807_3_0j6 n807_3_1j6
private theorem n807_2_1j5 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨419,1350,by decide,by decide⟩ : ℚ) (⟨1681,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_2_1v (by simp) n807_2_1t5
private theorem n807_2_1j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨419,1350,by decide,by decide⟩ : ℚ) (⟨1681,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes62) n807_2_1v (fun _ => activeSpan62) n807_2_1t6
private theorem n807_1_0j5 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨1681,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n807_2_0j5 n807_2_1j5
private theorem n807_1_0j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨1681,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n807_2_0j6 n807_2_1j6
private theorem n807_1_1j5 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨1681,5400,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n807_1_1v (by simp) n807_1_1t5
private theorem n807_1_1j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨1681,5400,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes62) n807_1_1v (fun _ => activeSpan62) n807_1_1t6
private theorem n807_0_0j5 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n807_1_0j5 n807_1_1j5
private theorem n807_0_0j6 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n807_1_0j6 n807_1_1j6
private theorem n807_0_0j4 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion69.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue807_valid endpointValue808_valid endpointPass807_4
private theorem n807_0_0j10 : SpanFeatureComponent (atomOwner ⟨807,by decide⟩) 62 (⟨31,100,by decide,by decide⟩ : ℚ) (⟨847,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion289.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue807_valid endpointValue808_valid endpointPass807_10
theorem atomReplay807 : Numerics.SpanFeatureBounds (atomOwner ⟨807,by decide⟩) (atomSpan ⟨807,by decide⟩) (atomLeft ⟨807,by decide⟩) (atomRight ⟨807,by decide⟩) := by
  have hs : atomSpan ⟨807,by decide⟩ = 62 := by decide +kernel
  have hl : atomLeft ⟨807,by decide⟩ = (⟨31,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨807,by decide⟩ = (⟨847,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n807_0_0j0
  · exact n807_0_0j1
  · exact n807_0_0j2
  · exact n807_0_0j3
  · exact n807_0_0j4
  · exact n807_0_0j5
  · exact n807_0_0j6
  · exact n807_0_0j7
  · exact n807_0_0j8
  · exact n807_0_0j9
  · exact n807_0_0j10
private theorem n808_0_0j0 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t0
private theorem n808_0_0j1 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t1
private theorem n808_0_0j2 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t2
private theorem n808_0_0j3 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t3
private theorem n808_0_0j6 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes62) n808_0_0v (fun _ => activeSpan62) n808_0_0t6
private theorem n808_0_0j7 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t7
private theorem n808_0_0j8 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t8
private theorem n808_0_0j9 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_0_0v (by simp) n808_0_0t9
private theorem n808_1_0j5 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨1699,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_1_0v (by simp) n808_1_0t5
private theorem n808_1_1j5 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨1699,5400,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n808_1_1v (by simp) n808_1_1t5
private theorem n808_0_0j5 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n808_1_0j5 n808_1_1j5
private theorem n808_0_0j4 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion69.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue808_valid endpointValue809_valid endpointPass808_4
private theorem n808_0_0j10 : SpanFeatureComponent (atomOwner ⟨808,by decide⟩) 62 (⟨847,2700,by decide,by decide⟩ : ℚ) (⟨63,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion289.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue808_valid endpointValue809_valid endpointPass808_10
theorem atomReplay808 : Numerics.SpanFeatureBounds (atomOwner ⟨808,by decide⟩) (atomSpan ⟨808,by decide⟩) (atomLeft ⟨808,by decide⟩) (atomRight ⟨808,by decide⟩) := by
  have hs : atomSpan ⟨808,by decide⟩ = 62 := by decide +kernel
  have hl : atomLeft ⟨808,by decide⟩ = (⟨847,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨808,by decide⟩ = (⟨63,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n808_0_0j0
  · exact n808_0_0j1
  · exact n808_0_0j2
  · exact n808_0_0j3
  · exact n808_0_0j4
  · exact n808_0_0j5
  · exact n808_0_0j6
  · exact n808_0_0j7
  · exact n808_0_0j8
  · exact n808_0_0j9
  · exact n808_0_0j10
private theorem n809_0_0j0 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t0
private theorem n809_0_0j1 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t1
private theorem n809_0_0j2 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t2
private theorem n809_0_0j3 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t3
private theorem n809_0_0j5 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t5
private theorem n809_0_0j6 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes63) n809_0_0v (fun _ => activeSpan63) n809_0_0t6
private theorem n809_0_0j7 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t7
private theorem n809_0_0j8 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t8
private theorem n809_0_0j9 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n809_0_0v (by simp) n809_0_0t9
private theorem n809_0_0j4 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion70.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue809_valid endpointValue810_valid endpointPass809_4
private theorem n809_0_0j10 : SpanFeatureComponent (atomOwner ⟨809,by decide⟩) 63 (⟨63,200,by decide,by decide⟩ : ℚ) (⟨427,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion290.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue809_valid endpointValue810_valid endpointPass809_10
theorem atomReplay809 : Numerics.SpanFeatureBounds (atomOwner ⟨809,by decide⟩) (atomSpan ⟨809,by decide⟩) (atomLeft ⟨809,by decide⟩) (atomRight ⟨809,by decide⟩) := by
  have hs : atomSpan ⟨809,by decide⟩ = 63 := by decide +kernel
  have hl : atomLeft ⟨809,by decide⟩ = (⟨63,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨809,by decide⟩ = (⟨427,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n809_0_0j0
  · exact n809_0_0j1
  · exact n809_0_0j2
  · exact n809_0_0j3
  · exact n809_0_0j4
  · exact n809_0_0j5
  · exact n809_0_0j6
  · exact n809_0_0j7
  · exact n809_0_0j8
  · exact n809_0_0j9
  · exact n809_0_0j10
private theorem n810_0_0j0 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t0
private theorem n810_0_0j1 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t1
private theorem n810_0_0j2 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t2
private theorem n810_0_0j3 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t3
private theorem n810_0_0j7 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t7
private theorem n810_0_0j8 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t8
private theorem n810_0_0j9 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_0_0v (by simp) n810_0_0t9
private theorem n810_2_0j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨127,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes63) n810_2_0v (fun _ => activeSpan63) n810_2_0t6
private theorem n810_3_0j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨54757,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_3_0v (by simp) n810_3_0t5
private theorem n810_3_1j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨54757,172800,by decide,by decide⟩ : ℚ) (⟨127,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_3_1v (by simp) n810_3_1t5
private theorem n810_2_0j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨127,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n810_3_0j5 n810_3_1j5
private theorem n810_2_1j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨127,400,by decide,by decide⟩ : ℚ) (⟨1721,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_2_1v (by simp) n810_2_1t5
private theorem n810_2_1j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨127,400,by decide,by decide⟩ : ℚ) (⟨1721,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes63) n810_2_1v (fun _ => activeSpan63) n810_2_1t6
private theorem n810_1_0j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨1721,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n810_2_0j5 n810_2_1j5
private theorem n810_1_0j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨1721,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n810_2_0j6 n810_2_1j6
private theorem n810_1_1j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨1721,5400,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n810_1_1v (by simp) n810_1_1t5
private theorem n810_2_2j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨1721,5400,by decide,by decide⟩ : ℚ) (⟨863,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes63) n810_2_2v (fun _ => activeSpan63) n810_2_2t6
private theorem n810_2_3j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨863,2700,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes63) n810_2_3v (fun _ => activeSpan63) n810_2_3t6
private theorem n810_1_1j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨1721,5400,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n810_2_2j6 n810_2_3j6
private theorem n810_0_0j5 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n810_1_0j5 n810_1_1j5
private theorem n810_0_0j6 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n810_1_0j6 n810_1_1j6
private theorem n810_0_0j4 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion70.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue810_valid endpointValue811_valid endpointPass810_4
private theorem n810_0_0j10 : SpanFeatureComponent (atomOwner ⟨810,by decide⟩) 63 (⟨427,1350,by decide,by decide⟩ : ℚ) (⟨8,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion290.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue810_valid endpointValue811_valid endpointPass810_10
theorem atomReplay810 : Numerics.SpanFeatureBounds (atomOwner ⟨810,by decide⟩) (atomSpan ⟨810,by decide⟩) (atomLeft ⟨810,by decide⟩) (atomRight ⟨810,by decide⟩) := by
  have hs : atomSpan ⟨810,by decide⟩ = 63 := by decide +kernel
  have hl : atomLeft ⟨810,by decide⟩ = (⟨427,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨810,by decide⟩ = (⟨8,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n810_0_0j0
  · exact n810_0_0j1
  · exact n810_0_0j2
  · exact n810_0_0j3
  · exact n810_0_0j4
  · exact n810_0_0j5
  · exact n810_0_0j6
  · exact n810_0_0j7
  · exact n810_0_0j8
  · exact n810_0_0j9
  · exact n810_0_0j10
private theorem n811_0_0j0 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t0
private theorem n811_0_0j1 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t1
private theorem n811_0_0j2 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t2
private theorem n811_0_0j3 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t3
private theorem n811_0_0j7 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t7
private theorem n811_0_0j8 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t8
private theorem n811_0_0j9 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_0_0v (by simp) n811_0_0t9
private theorem n811_2_0j6 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨173,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes64) n811_2_0v (fun _ => activeSpan64) n811_2_0t6
private theorem n811_3_0j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨55313,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_3_0v (by simp) n811_3_0t5
private theorem n811_3_1j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨55313,172800,by decide,by decide⟩ : ℚ) (⟨173,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_3_1v (by simp) n811_3_1t5
private theorem n811_2_0j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨173,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n811_3_0j5 n811_3_1j5
private theorem n811_2_1j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨173,540,by decide,by decide⟩ : ℚ) (⟨347,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_2_1v (by simp) n811_2_1t5
private theorem n811_2_1j6 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨173,540,by decide,by decide⟩ : ℚ) (⟨347,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes64) n811_2_1v (fun _ => activeSpan64) n811_2_1t6
private theorem n811_1_0j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨347,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n811_2_0j5 n811_2_1j5
private theorem n811_1_0j6 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨347,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n811_2_0j6 n811_2_1j6
private theorem n811_1_1j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨347,1080,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n811_1_1v (by simp) n811_1_1t5
private theorem n811_1_1j6 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨347,1080,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes64) n811_1_1v (fun _ => activeSpan64) n811_1_1t6
private theorem n811_0_0j5 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n811_1_0j5 n811_1_1j5
private theorem n811_0_0j6 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n811_1_0j6 n811_1_1j6
private theorem n811_0_0j4 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion71.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue811_valid endpointValue812_valid endpointPass811_4
private theorem n811_0_0j10 : SpanFeatureComponent (atomOwner ⟨811,by decide⟩) 64 (⟨8,25,by decide,by decide⟩ : ℚ) (⟨437,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion291.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue811_valid endpointValue812_valid endpointPass811_10
theorem atomReplay811 : Numerics.SpanFeatureBounds (atomOwner ⟨811,by decide⟩) (atomSpan ⟨811,by decide⟩) (atomLeft ⟨811,by decide⟩) (atomRight ⟨811,by decide⟩) := by
  have hs : atomSpan ⟨811,by decide⟩ = 64 := by decide +kernel
  have hl : atomLeft ⟨811,by decide⟩ = (⟨8,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨811,by decide⟩ = (⟨437,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n811_0_0j0
  · exact n811_0_0j1
  · exact n811_0_0j2
  · exact n811_0_0j3
  · exact n811_0_0j4
  · exact n811_0_0j5
  · exact n811_0_0j6
  · exact n811_0_0j7
  · exact n811_0_0j8
  · exact n811_0_0j9
  · exact n811_0_0j10
private theorem n812_0_0j0 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t0
private theorem n812_0_0j1 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t1
private theorem n812_0_0j2 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t2
private theorem n812_0_0j3 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t3
private theorem n812_0_0j6 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes64) n812_0_0v (fun _ => activeSpan64) n812_0_0t6
private theorem n812_0_0j7 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t7
private theorem n812_0_0j8 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t8
private theorem n812_0_0j9 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_0_0v (by simp) n812_0_0t9
private theorem n812_2_0j5 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨83,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_2_0v (by simp) n812_2_0t5
private theorem n812_2_1j5 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨83,256,by decide,by decide⟩ : ℚ) (⟨1753,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_2_1v (by simp) n812_2_1t5
private theorem n812_1_0j5 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨1753,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n812_2_0j5 n812_2_1j5
private theorem n812_1_1j5 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨1753,5400,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n812_1_1v (by simp) n812_1_1t5
private theorem n812_0_0j5 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n812_1_0j5 n812_1_1j5
private theorem n812_0_0j4 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion71.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue812_valid endpointValue813_valid endpointPass812_4
private theorem n812_0_0j10 : SpanFeatureComponent (atomOwner ⟨812,by decide⟩) 64 (⟨437,1350,by decide,by decide⟩ : ℚ) (⟨13,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion291.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue812_valid endpointValue813_valid endpointPass812_10
theorem atomReplay812 : Numerics.SpanFeatureBounds (atomOwner ⟨812,by decide⟩) (atomSpan ⟨812,by decide⟩) (atomLeft ⟨812,by decide⟩) (atomRight ⟨812,by decide⟩) := by
  have hs : atomSpan ⟨812,by decide⟩ = 64 := by decide +kernel
  have hl : atomLeft ⟨812,by decide⟩ = (⟨437,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨812,by decide⟩ = (⟨13,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n812_0_0j0
  · exact n812_0_0j1
  · exact n812_0_0j2
  · exact n812_0_0j3
  · exact n812_0_0j4
  · exact n812_0_0j5
  · exact n812_0_0j6
  · exact n812_0_0j7
  · exact n812_0_0j8
  · exact n812_0_0j9
  · exact n812_0_0j10
private theorem n813_0_0j0 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t0
private theorem n813_0_0j1 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t1
private theorem n813_0_0j2 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t2
private theorem n813_0_0j3 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t3
private theorem n813_0_0j5 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t5
private theorem n813_0_0j6 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes65) n813_0_0v (fun _ => activeSpan65) n813_0_0t6
private theorem n813_0_0j7 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t7
private theorem n813_0_0j8 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t8
private theorem n813_0_0j9 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n813_0_0v (by simp) n813_0_0t9
private theorem n813_0_0j4 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion72.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue813_valid endpointValue814_valid endpointPass813_4
private theorem n813_0_0j10 : SpanFeatureComponent (atomOwner ⟨813,by decide⟩) 65 (⟨13,40,by decide,by decide⟩ : ℚ) (⟨881,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion292.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue813_valid endpointValue814_valid endpointPass813_10
theorem atomReplay813 : Numerics.SpanFeatureBounds (atomOwner ⟨813,by decide⟩) (atomSpan ⟨813,by decide⟩) (atomLeft ⟨813,by decide⟩) (atomRight ⟨813,by decide⟩) := by
  have hs : atomSpan ⟨813,by decide⟩ = 65 := by decide +kernel
  have hl : atomLeft ⟨813,by decide⟩ = (⟨13,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨813,by decide⟩ = (⟨881,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n813_0_0j0
  · exact n813_0_0j1
  · exact n813_0_0j2
  · exact n813_0_0j3
  · exact n813_0_0j4
  · exact n813_0_0j5
  · exact n813_0_0j6
  · exact n813_0_0j7
  · exact n813_0_0j8
  · exact n813_0_0j9
  · exact n813_0_0j10
private theorem n814_0_0j0 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t0
private theorem n814_0_0j1 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t1
private theorem n814_0_0j2 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t2
private theorem n814_0_0j3 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t3
private theorem n814_0_0j7 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t7
private theorem n814_0_0j8 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t8
private theorem n814_0_0j9 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_0_0v (by simp) n814_0_0t9
private theorem n814_2_0j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨131,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes65) n814_2_0v (fun _ => activeSpan65) n814_2_0t6
private theorem n814_3_0j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨11297,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_3_0v (by simp) n814_3_0t5
private theorem n814_3_1j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨11297,34560,by decide,by decide⟩ : ℚ) (⟨131,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_3_1v (by simp) n814_3_1t5
private theorem n814_2_0j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨131,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n814_3_0j5 n814_3_1j5
private theorem n814_2_1j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨131,400,by decide,by decide⟩ : ℚ) (⟨71,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_2_1v (by simp) n814_2_1t5
private theorem n814_2_1j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨131,400,by decide,by decide⟩ : ℚ) (⟨71,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes65) n814_2_1v (fun _ => activeSpan65) n814_2_1t6
private theorem n814_1_0j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨71,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n814_2_0j5 n814_2_1j5
private theorem n814_1_0j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨71,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n814_2_0j6 n814_2_1j6
private theorem n814_1_1j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨71,216,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n814_1_1v (by simp) n814_1_1t5
private theorem n814_2_2j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨71,216,by decide,by decide⟩ : ℚ) (⟨89,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes65) n814_2_2v (fun _ => activeSpan65) n814_2_2t6
private theorem n814_2_3j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨89,270,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes65) n814_2_3v (fun _ => activeSpan65) n814_2_3t6
private theorem n814_1_1j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨71,216,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n814_2_2j6 n814_2_3j6
private theorem n814_0_0j5 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n814_1_0j5 n814_1_1j5
private theorem n814_0_0j6 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n814_1_0j6 n814_1_1j6
private theorem n814_0_0j4 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion72.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue814_valid endpointValue815_valid endpointPass814_4
private theorem n814_0_0j10 : SpanFeatureComponent (atomOwner ⟨814,by decide⟩) 65 (⟨881,2700,by decide,by decide⟩ : ℚ) (⟨33,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion292.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue814_valid endpointValue815_valid endpointPass814_10
theorem atomReplay814 : Numerics.SpanFeatureBounds (atomOwner ⟨814,by decide⟩) (atomSpan ⟨814,by decide⟩) (atomLeft ⟨814,by decide⟩) (atomRight ⟨814,by decide⟩) := by
  have hs : atomSpan ⟨814,by decide⟩ = 65 := by decide +kernel
  have hl : atomLeft ⟨814,by decide⟩ = (⟨881,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨814,by decide⟩ = (⟨33,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n814_0_0j0
  · exact n814_0_0j1
  · exact n814_0_0j2
  · exact n814_0_0j3
  · exact n814_0_0j4
  · exact n814_0_0j5
  · exact n814_0_0j6
  · exact n814_0_0j7
  · exact n814_0_0j8
  · exact n814_0_0j9
  · exact n814_0_0j10
private theorem n815_0_0j0 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t0
private theorem n815_0_0j1 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t1
private theorem n815_0_0j2 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t2
private theorem n815_0_0j3 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t3
private theorem n815_0_0j7 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t7
private theorem n815_0_0j8 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t8
private theorem n815_0_0j9 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_0_0v (by simp) n815_0_0t9
private theorem n815_1_0j5 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨223,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_1_0v (by simp) n815_1_0t5
private theorem n815_2_0j6 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨57041,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes66) n815_2_0v (fun _ => activeSpan66) n815_2_0t6
private theorem n815_2_1j6 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨57041,172800,by decide,by decide⟩ : ℚ) (⟨223,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes66) n815_2_1v (fun _ => activeSpan66) n815_2_1t6
private theorem n815_1_0j6 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨223,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n815_2_0j6 n815_2_1j6
private theorem n815_1_1j5 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨223,675,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n815_1_1v (by simp) n815_1_1t5
private theorem n815_1_1j6 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨223,675,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes66) n815_1_1v (fun _ => activeSpan66) n815_1_1t6
private theorem n815_0_0j5 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n815_1_0j5 n815_1_1j5
private theorem n815_0_0j6 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n815_1_0j6 n815_1_1j6
private theorem n815_0_0j4 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion73.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue815_valid endpointValue816_valid endpointPass815_4
private theorem n815_0_0j10 : SpanFeatureComponent (atomOwner ⟨815,by decide⟩) 66 (⟨33,100,by decide,by decide⟩ : ℚ) (⟨1789,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion293.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue815_valid endpointValue816_valid endpointPass815_10
theorem atomReplay815 : Numerics.SpanFeatureBounds (atomOwner ⟨815,by decide⟩) (atomSpan ⟨815,by decide⟩) (atomLeft ⟨815,by decide⟩) (atomRight ⟨815,by decide⟩) := by
  have hs : atomSpan ⟨815,by decide⟩ = 66 := by decide +kernel
  have hl : atomLeft ⟨815,by decide⟩ = (⟨33,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨815,by decide⟩ = (⟨1789,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n815_0_0j0
  · exact n815_0_0j1
  · exact n815_0_0j2
  · exact n815_0_0j3
  · exact n815_0_0j4
  · exact n815_0_0j5
  · exact n815_0_0j6
  · exact n815_0_0j7
  · exact n815_0_0j8
  · exact n815_0_0j9
  · exact n815_0_0j10
private theorem n816_0_0j0 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t0
private theorem n816_0_0j1 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t1
private theorem n816_0_0j2 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t2
private theorem n816_0_0j3 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t3
private theorem n816_0_0j7 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t7
private theorem n816_0_0j8 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t8
private theorem n816_0_0j9 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_0_0v (by simp) n816_0_0t9
private theorem n816_1_0j6 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨133,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes66) n816_1_0v (fun _ => activeSpan66) n816_1_0t6
private theorem n816_2_0j5 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨57349,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_2_0v (by simp) n816_2_0t5
private theorem n816_2_1j5 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨57349,172800,by decide,by decide⟩ : ℚ) (⟨133,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_2_1v (by simp) n816_2_1t5
private theorem n816_1_0j5 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨133,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n816_2_0j5 n816_2_1j5
private theorem n816_1_1j5 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨133,400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n816_1_1v (by simp) n816_1_1t5
private theorem n816_1_1j6 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨133,400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes66) n816_1_1v (fun _ => activeSpan66) n816_1_1t6
private theorem n816_0_0j5 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n816_1_0j5 n816_1_1j5
private theorem n816_0_0j6 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n816_1_0j6 n816_1_1j6
private theorem n816_0_0j4 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion73.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue816_valid endpointValue817_valid endpointPass816_4
private theorem n816_0_0j10 : SpanFeatureComponent (atomOwner ⟨816,by decide⟩) 66 (⟨1789,5400,by decide,by decide⟩ : ℚ) (⟨901,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion293.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue816_valid endpointValue817_valid endpointPass816_10
theorem atomReplay816 : Numerics.SpanFeatureBounds (atomOwner ⟨816,by decide⟩) (atomSpan ⟨816,by decide⟩) (atomLeft ⟨816,by decide⟩) (atomRight ⟨816,by decide⟩) := by
  have hs : atomSpan ⟨816,by decide⟩ = 66 := by decide +kernel
  have hl : atomLeft ⟨816,by decide⟩ = (⟨1789,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨816,by decide⟩ = (⟨901,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n816_0_0j0
  · exact n816_0_0j1
  · exact n816_0_0j2
  · exact n816_0_0j3
  · exact n816_0_0j4
  · exact n816_0_0j5
  · exact n816_0_0j6
  · exact n816_0_0j7
  · exact n816_0_0j8
  · exact n816_0_0j9
  · exact n816_0_0j10
private theorem n817_0_0j0 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t0
private theorem n817_0_0j1 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t1
private theorem n817_0_0j2 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t2
private theorem n817_0_0j3 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t3
private theorem n817_0_0j6 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes66) n817_0_0v (fun _ => activeSpan66) n817_0_0t6
private theorem n817_0_0j7 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t7
private theorem n817_0_0j8 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t8
private theorem n817_0_0j9 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_0_0v (by simp) n817_0_0t9
private theorem n817_2_0j5 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨2139,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_2_0v (by simp) n817_2_0t5
private theorem n817_2_1j5 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨2139,6400,by decide,by decide⟩ : ℚ) (⟨1807,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_2_1v (by simp) n817_2_1t5
private theorem n817_1_0j5 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨1807,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n817_2_0j5 n817_2_1j5
private theorem n817_1_1j5 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨1807,5400,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n817_1_1v (by simp) n817_1_1t5
private theorem n817_0_0j5 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n817_1_0j5 n817_1_1j5
private theorem n817_0_0j4 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion73.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue817_valid endpointValue818_valid endpointPass817_4
private theorem n817_0_0j10 : SpanFeatureComponent (atomOwner ⟨817,by decide⟩) 66 (⟨901,2700,by decide,by decide⟩ : ℚ) (⟨67,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion293.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue817_valid endpointValue818_valid endpointPass817_10
theorem atomReplay817 : Numerics.SpanFeatureBounds (atomOwner ⟨817,by decide⟩) (atomSpan ⟨817,by decide⟩) (atomLeft ⟨817,by decide⟩) (atomRight ⟨817,by decide⟩) := by
  have hs : atomSpan ⟨817,by decide⟩ = 66 := by decide +kernel
  have hl : atomLeft ⟨817,by decide⟩ = (⟨901,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨817,by decide⟩ = (⟨67,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n817_0_0j0
  · exact n817_0_0j1
  · exact n817_0_0j2
  · exact n817_0_0j3
  · exact n817_0_0j4
  · exact n817_0_0j5
  · exact n817_0_0j6
  · exact n817_0_0j7
  · exact n817_0_0j8
  · exact n817_0_0j9
  · exact n817_0_0j10
private theorem n818_0_0j0 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t0
private theorem n818_0_0j1 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t1
private theorem n818_0_0j2 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t2
private theorem n818_0_0j3 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t3
private theorem n818_0_0j5 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t5
private theorem n818_0_0j6 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes67) n818_0_0v (fun _ => activeSpan67) n818_0_0t6
private theorem n818_0_0j7 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t7
private theorem n818_0_0j8 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t8
private theorem n818_0_0j9 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n818_0_0v (by simp) n818_0_0t9
private theorem n818_0_0j4 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion74.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue818_valid endpointValue819_valid endpointPass818_4
private theorem n818_0_0j10 : SpanFeatureComponent (atomOwner ⟨818,by decide⟩) 67 (⟨67,200,by decide,by decide⟩ : ℚ) (⟨227,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion294.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue818_valid endpointValue819_valid endpointPass818_10
theorem atomReplay818 : Numerics.SpanFeatureBounds (atomOwner ⟨818,by decide⟩) (atomSpan ⟨818,by decide⟩) (atomLeft ⟨818,by decide⟩) (atomRight ⟨818,by decide⟩) := by
  have hs : atomSpan ⟨818,by decide⟩ = 67 := by decide +kernel
  have hl : atomLeft ⟨818,by decide⟩ = (⟨67,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨818,by decide⟩ = (⟨227,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n818_0_0j0
  · exact n818_0_0j1
  · exact n818_0_0j2
  · exact n818_0_0j3
  · exact n818_0_0j4
  · exact n818_0_0j5
  · exact n818_0_0j6
  · exact n818_0_0j7
  · exact n818_0_0j8
  · exact n818_0_0j9
  · exact n818_0_0j10
private theorem n819_0_0j0 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t0
private theorem n819_0_0j1 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t1
private theorem n819_0_0j2 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t2
private theorem n819_0_0j3 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t3
private theorem n819_0_0j7 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t7
private theorem n819_0_0j8 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t8
private theorem n819_0_0j9 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_0_0v (by simp) n819_0_0t9
private theorem n819_1_0j6 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨27,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes67) n819_1_0v (fun _ => activeSpan67) n819_1_0t6
private theorem n819_3_0j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨17233,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_3_0v (by simp) n819_3_0t5
private theorem n819_3_1j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨17233,51200,by decide,by decide⟩ : ℚ) (⟨58213,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_3_1v (by simp) n819_3_1t5
private theorem n819_2_0j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨58213,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n819_3_0j5 n819_3_1j5
private theorem n819_2_1j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨58213,172800,by decide,by decide⟩ : ℚ) (⟨27,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_2_1v (by simp) n819_2_1t5
private theorem n819_1_0j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨27,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n819_2_0j5 n819_2_1j5
private theorem n819_1_1j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨27,80,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n819_1_1v (by simp) n819_1_1t5
private theorem n819_1_1j6 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨27,80,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes67) n819_1_1v (fun _ => activeSpan67) n819_1_1t6
private theorem n819_0_0j5 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n819_1_0j5 n819_1_1j5
private theorem n819_0_0j6 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n819_1_0j6 n819_1_1j6
private theorem n819_0_0j4 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion74.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue819_valid endpointValue820_valid endpointPass819_4
private theorem n819_0_0j10 : SpanFeatureComponent (atomOwner ⟨819,by decide⟩) 67 (⟨227,675,by decide,by decide⟩ : ℚ) (⟨1829,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion294.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue819_valid endpointValue820_valid endpointPass819_10
theorem atomReplay819 : Numerics.SpanFeatureBounds (atomOwner ⟨819,by decide⟩) (atomSpan ⟨819,by decide⟩) (atomLeft ⟨819,by decide⟩) (atomRight ⟨819,by decide⟩) := by
  have hs : atomSpan ⟨819,by decide⟩ = 67 := by decide +kernel
  have hl : atomLeft ⟨819,by decide⟩ = (⟨227,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨819,by decide⟩ = (⟨1829,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n819_0_0j0
  · exact n819_0_0j1
  · exact n819_0_0j2
  · exact n819_0_0j3
  · exact n819_0_0j4
  · exact n819_0_0j5
  · exact n819_0_0j6
  · exact n819_0_0j7
  · exact n819_0_0j8
  · exact n819_0_0j9
  · exact n819_0_0j10
private theorem n820_0_0j0 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t0
private theorem n820_0_0j1 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t1
private theorem n820_0_0j2 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t2
private theorem n820_0_0j3 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t3
private theorem n820_0_0j7 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t7
private theorem n820_0_0j8 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t8
private theorem n820_0_0j9 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_0_0v (by simp) n820_0_0t9
private theorem n820_1_0j6 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨917,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes67) n820_1_0v (fun _ => activeSpan67) n820_1_0t6
private theorem n820_2_0j5 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨2171,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_2_0v (by simp) n820_2_0t5
private theorem n820_2_1j5 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨2171,6400,by decide,by decide⟩ : ℚ) (⟨917,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_2_1v (by simp) n820_2_1t5
private theorem n820_1_0j5 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨917,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n820_2_0j5 n820_2_1j5
private theorem n820_1_1j5 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨917,2700,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n820_1_1v (by simp) n820_1_1t5
private theorem n820_1_1j6 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨917,2700,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes67) n820_1_1v (fun _ => activeSpan67) n820_1_1t6
private theorem n820_0_0j5 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n820_1_0j5 n820_1_1j5
private theorem n820_0_0j6 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n820_1_0j6 n820_1_1j6
private theorem n820_0_0j4 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion74.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue820_valid endpointValue821_valid endpointPass820_4
private theorem n820_0_0j10 : SpanFeatureComponent (atomOwner ⟨820,by decide⟩) 67 (⟨1829,5400,by decide,by decide⟩ : ℚ) (⟨17,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion294.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue820_valid endpointValue821_valid endpointPass820_10
theorem atomReplay820 : Numerics.SpanFeatureBounds (atomOwner ⟨820,by decide⟩) (atomSpan ⟨820,by decide⟩) (atomLeft ⟨820,by decide⟩) (atomRight ⟨820,by decide⟩) := by
  have hs : atomSpan ⟨820,by decide⟩ = 67 := by decide +kernel
  have hl : atomLeft ⟨820,by decide⟩ = (⟨1829,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨820,by decide⟩ = (⟨17,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n820_0_0j0
  · exact n820_0_0j1
  · exact n820_0_0j2
  · exact n820_0_0j3
  · exact n820_0_0j4
  · exact n820_0_0j5
  · exact n820_0_0j6
  · exact n820_0_0j7
  · exact n820_0_0j8
  · exact n820_0_0j9
  · exact n820_0_0j10
private theorem n821_0_0j0 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t0
private theorem n821_0_0j1 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t1
private theorem n821_0_0j2 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t2
private theorem n821_0_0j3 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t3
private theorem n821_0_0j7 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t7
private theorem n821_0_0j8 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t8
private theorem n821_0_0j9 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_0_0v (by simp) n821_0_0t9
private theorem n821_1_0j5 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨919,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_1_0v (by simp) n821_1_0t5
private theorem n821_2_0j6 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨58769,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes68) n821_2_0v (fun _ => activeSpan68) n821_2_0t6
private theorem n821_2_1j6 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨58769,172800,by decide,by decide⟩ : ℚ) (⟨919,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes68) n821_2_1v (fun _ => activeSpan68) n821_2_1t6
private theorem n821_1_0j6 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨919,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n821_2_0j6 n821_2_1j6
private theorem n821_1_1j5 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨919,2700,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n821_1_1v (by simp) n821_1_1t5
private theorem n821_1_1j6 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨919,2700,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes68) n821_1_1v (fun _ => activeSpan68) n821_1_1t6
private theorem n821_0_0j5 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n821_1_0j5 n821_1_1j5
private theorem n821_0_0j6 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n821_1_0j6 n821_1_1j6
private theorem n821_0_0j4 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion75.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue821_valid endpointValue822_valid endpointPass821_4
private theorem n821_0_0j10 : SpanFeatureComponent (atomOwner ⟨821,by decide⟩) 68 (⟨17,50,by decide,by decide⟩ : ℚ) (⟨1843,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion295.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue821_valid endpointValue822_valid endpointPass821_10
theorem atomReplay821 : Numerics.SpanFeatureBounds (atomOwner ⟨821,by decide⟩) (atomSpan ⟨821,by decide⟩) (atomLeft ⟨821,by decide⟩) (atomRight ⟨821,by decide⟩) := by
  have hs : atomSpan ⟨821,by decide⟩ = 68 := by decide +kernel
  have hl : atomLeft ⟨821,by decide⟩ = (⟨17,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨821,by decide⟩ = (⟨1843,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n821_0_0j0
  · exact n821_0_0j1
  · exact n821_0_0j2
  · exact n821_0_0j3
  · exact n821_0_0j4
  · exact n821_0_0j5
  · exact n821_0_0j6
  · exact n821_0_0j7
  · exact n821_0_0j8
  · exact n821_0_0j9
  · exact n821_0_0j10
private theorem n822_0_0j0 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t0
private theorem n822_0_0j1 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t1
private theorem n822_0_0j2 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t2
private theorem n822_0_0j3 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t3
private theorem n822_0_0j7 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t7
private theorem n822_0_0j8 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t8
private theorem n822_0_0j9 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_0_0v (by simp) n822_0_0t9
private theorem n822_1_0j6 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨137,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes68) n822_1_0v (fun _ => activeSpan68) n822_1_0t6
private theorem n822_3_0j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨17489,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_3_0v (by simp) n822_3_0t5
private theorem n822_3_1j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨17489,51200,by decide,by decide⟩ : ℚ) (⟨59077,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_3_1v (by simp) n822_3_1t5
private theorem n822_2_0j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨59077,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n822_3_0j5 n822_3_1j5
private theorem n822_2_1j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨59077,172800,by decide,by decide⟩ : ℚ) (⟨137,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_2_1v (by simp) n822_2_1t5
private theorem n822_1_0j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨137,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n822_2_0j5 n822_2_1j5
private theorem n822_1_1j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨137,400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n822_1_1v (by simp) n822_1_1t5
private theorem n822_1_1j6 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨137,400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes68) n822_1_1v (fun _ => activeSpan68) n822_1_1t6
private theorem n822_0_0j5 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n822_1_0j5 n822_1_1j5
private theorem n822_0_0j6 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n822_1_0j6 n822_1_1j6
private theorem n822_0_0j4 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion75.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue822_valid endpointValue823_valid endpointPass822_4
private theorem n822_0_0j10 : SpanFeatureComponent (atomOwner ⟨822,by decide⟩) 68 (⟨1843,5400,by decide,by decide⟩ : ℚ) (⟨232,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion295.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue822_valid endpointValue823_valid endpointPass822_10
theorem atomReplay822 : Numerics.SpanFeatureBounds (atomOwner ⟨822,by decide⟩) (atomSpan ⟨822,by decide⟩) (atomLeft ⟨822,by decide⟩) (atomRight ⟨822,by decide⟩) := by
  have hs : atomSpan ⟨822,by decide⟩ = 68 := by decide +kernel
  have hl : atomLeft ⟨822,by decide⟩ = (⟨1843,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨822,by decide⟩ = (⟨232,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n822_0_0j0
  · exact n822_0_0j1
  · exact n822_0_0j2
  · exact n822_0_0j3
  · exact n822_0_0j4
  · exact n822_0_0j5
  · exact n822_0_0j6
  · exact n822_0_0j7
  · exact n822_0_0j8
  · exact n822_0_0j9
  · exact n822_0_0j10
private theorem n823_0_0j0 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t0
private theorem n823_0_0j1 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t1
private theorem n823_0_0j2 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t2
private theorem n823_0_0j3 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t3
private theorem n823_0_0j6 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes68) n823_0_0v (fun _ => activeSpan68) n823_0_0t6
private theorem n823_0_0j7 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t7
private theorem n823_0_0j8 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t8
private theorem n823_0_0j9 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_0_0v (by simp) n823_0_0t9
private theorem n823_3_0j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨475507,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_3_0v (by simp) n823_3_0t5
private theorem n823_3_1j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨475507,1382400,by decide,by decide⟩ : ℚ) (⟨2203,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_3_1v (by simp) n823_3_1t5
private theorem n823_2_0j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨2203,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n823_3_0j5 n823_3_1j5
private theorem n823_2_1j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨2203,6400,by decide,by decide⟩ : ℚ) (⟨1861,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_2_1v (by simp) n823_2_1t5
private theorem n823_1_0j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨1861,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n823_2_0j5 n823_2_1j5
private theorem n823_1_1j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨1861,5400,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n823_1_1v (by simp) n823_1_1t5
private theorem n823_0_0j5 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n823_1_0j5 n823_1_1j5
private theorem n823_0_0j4 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion75.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue823_valid endpointValue824_valid endpointPass823_4
private theorem n823_0_0j10 : SpanFeatureComponent (atomOwner ⟨823,by decide⟩) 68 (⟨232,675,by decide,by decide⟩ : ℚ) (⟨69,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion295.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue823_valid endpointValue824_valid endpointPass823_10
theorem atomReplay823 : Numerics.SpanFeatureBounds (atomOwner ⟨823,by decide⟩) (atomSpan ⟨823,by decide⟩) (atomLeft ⟨823,by decide⟩) (atomRight ⟨823,by decide⟩) := by
  have hs : atomSpan ⟨823,by decide⟩ = 68 := by decide +kernel
  have hl : atomLeft ⟨823,by decide⟩ = (⟨232,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨823,by decide⟩ = (⟨69,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n823_0_0j0
  · exact n823_0_0j1
  · exact n823_0_0j2
  · exact n823_0_0j3
  · exact n823_0_0j4
  · exact n823_0_0j5
  · exact n823_0_0j6
  · exact n823_0_0j7
  · exact n823_0_0j8
  · exact n823_0_0j9
  · exact n823_0_0j10
private theorem n824_0_0j0 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t0
private theorem n824_0_0j1 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t1
private theorem n824_0_0j2 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t2
private theorem n824_0_0j3 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t3
private theorem n824_0_0j5 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t5
private theorem n824_0_0j6 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes69) n824_0_0v (fun _ => activeSpan69) n824_0_0t6
private theorem n824_0_0j7 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t7
private theorem n824_0_0j8 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t8
private theorem n824_0_0j9 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n824_0_0v (by simp) n824_0_0t9
private theorem n824_0_0j4 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion76.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue824_valid endpointValue825_valid endpointPass824_4
private theorem n824_0_0j10 : SpanFeatureComponent (atomOwner ⟨824,by decide⟩) 69 (⟨69,200,by decide,by decide⟩ : ℚ) (⟨187,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion296.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue824_valid endpointValue825_valid endpointPass824_10
theorem atomReplay824 : Numerics.SpanFeatureBounds (atomOwner ⟨824,by decide⟩) (atomSpan ⟨824,by decide⟩) (atomLeft ⟨824,by decide⟩) (atomRight ⟨824,by decide⟩) := by
  have hs : atomSpan ⟨824,by decide⟩ = 69 := by decide +kernel
  have hl : atomLeft ⟨824,by decide⟩ = (⟨69,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨824,by decide⟩ = (⟨187,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n824_0_0j0
  · exact n824_0_0j1
  · exact n824_0_0j2
  · exact n824_0_0j3
  · exact n824_0_0j4
  · exact n824_0_0j5
  · exact n824_0_0j6
  · exact n824_0_0j7
  · exact n824_0_0j8
  · exact n824_0_0j9
  · exact n824_0_0j10
private theorem n825_0_0j0 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t0
private theorem n825_0_0j1 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t1
private theorem n825_0_0j2 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t2
private theorem n825_0_0j3 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t3
private theorem n825_0_0j7 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t7
private theorem n825_0_0j8 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t8
private theorem n825_0_0j9 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_0_0v (by simp) n825_0_0t9
private theorem n825_1_0j6 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨139,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes69) n825_1_0v (fun _ => activeSpan69) n825_1_0t6
private theorem n825_3_0j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨3549,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_3_0v (by simp) n825_3_0t5
private theorem n825_3_1j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨3549,10240,by decide,by decide⟩ : ℚ) (⟨59941,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_3_1v (by simp) n825_3_1t5
private theorem n825_2_0j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨59941,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n825_3_0j5 n825_3_1j5
private theorem n825_2_1j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨59941,172800,by decide,by decide⟩ : ℚ) (⟨139,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_2_1v (by simp) n825_2_1t5
private theorem n825_1_0j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨139,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n825_2_0j5 n825_2_1j5
private theorem n825_1_1j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨139,400,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n825_1_1v (by simp) n825_1_1t5
private theorem n825_1_1j6 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨139,400,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes69) n825_1_1v (fun _ => activeSpan69) n825_1_1t6
private theorem n825_0_0j5 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n825_1_0j5 n825_1_1j5
private theorem n825_0_0j6 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n825_1_0j6 n825_1_1j6
private theorem n825_0_0j4 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion76.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue825_valid endpointValue826_valid endpointPass825_4
private theorem n825_0_0j10 : SpanFeatureComponent (atomOwner ⟨825,by decide⟩) 69 (⟨187,540,by decide,by decide⟩ : ℚ) (⟨1883,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion296.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue825_valid endpointValue826_valid endpointPass825_10
theorem atomReplay825 : Numerics.SpanFeatureBounds (atomOwner ⟨825,by decide⟩) (atomSpan ⟨825,by decide⟩) (atomLeft ⟨825,by decide⟩) (atomRight ⟨825,by decide⟩) := by
  have hs : atomSpan ⟨825,by decide⟩ = 69 := by decide +kernel
  have hl : atomLeft ⟨825,by decide⟩ = (⟨187,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨825,by decide⟩ = (⟨1883,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n825_0_0j0
  · exact n825_0_0j1
  · exact n825_0_0j2
  · exact n825_0_0j3
  · exact n825_0_0j4
  · exact n825_0_0j5
  · exact n825_0_0j6
  · exact n825_0_0j7
  · exact n825_0_0j8
  · exact n825_0_0j9
  · exact n825_0_0j10
private theorem n826_0_0j0 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t0
private theorem n826_0_0j1 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t1
private theorem n826_0_0j2 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t2
private theorem n826_0_0j3 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t3
private theorem n826_0_0j7 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t7
private theorem n826_0_0j8 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t8
private theorem n826_0_0j9 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_0_0v (by simp) n826_0_0t9
private theorem n826_1_0j6 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨236,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes69) n826_1_0v (fun _ => activeSpan69) n826_1_0t6
private theorem n826_3_0j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨482419,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_3_0v (by simp) n826_3_0t5
private theorem n826_3_1j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨482419,1382400,by decide,by decide⟩ : ℚ) (⟨447,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_3_1v (by simp) n826_3_1t5
private theorem n826_2_0j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨447,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n826_3_0j5 n826_3_1j5
private theorem n826_2_1j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨447,1280,by decide,by decide⟩ : ℚ) (⟨236,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_2_1v (by simp) n826_2_1t5
private theorem n826_1_0j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨236,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n826_2_0j5 n826_2_1j5
private theorem n826_1_1j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨236,675,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n826_1_1v (by simp) n826_1_1t5
private theorem n826_2_2j6 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨236,675,by decide,by decide⟩ : ℚ) (⟨60463,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes69) n826_2_2v (fun _ => activeSpan69) n826_2_2t6
private theorem n826_2_3j6 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨60463,172800,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes69) n826_2_3v (fun _ => activeSpan69) n826_2_3t6
private theorem n826_1_1j6 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨236,675,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n826_2_2j6 n826_2_3j6
private theorem n826_0_0j5 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n826_1_0j5 n826_1_1j5
private theorem n826_0_0j6 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n826_1_0j6 n826_1_1j6
private theorem n826_0_0j4 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion76.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue826_valid endpointValue827_valid endpointPass826_4
private theorem n826_0_0j10 : SpanFeatureComponent (atomOwner ⟨826,by decide⟩) 69 (⟨1883,5400,by decide,by decide⟩ : ℚ) (⟨7,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion296.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue826_valid endpointValue827_valid endpointPass826_10
theorem atomReplay826 : Numerics.SpanFeatureBounds (atomOwner ⟨826,by decide⟩) (atomSpan ⟨826,by decide⟩) (atomLeft ⟨826,by decide⟩) (atomRight ⟨826,by decide⟩) := by
  have hs : atomSpan ⟨826,by decide⟩ = 69 := by decide +kernel
  have hl : atomLeft ⟨826,by decide⟩ = (⟨1883,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨826,by decide⟩ = (⟨7,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n826_0_0j0
  · exact n826_0_0j1
  · exact n826_0_0j2
  · exact n826_0_0j3
  · exact n826_0_0j4
  · exact n826_0_0j5
  · exact n826_0_0j6
  · exact n826_0_0j7
  · exact n826_0_0j8
  · exact n826_0_0j9
  · exact n826_0_0j10
private theorem n827_0_0j0 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t0
private theorem n827_0_0j1 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t1
private theorem n827_0_0j2 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t2
private theorem n827_0_0j3 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t3
private theorem n827_0_0j7 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t7
private theorem n827_0_0j8 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t8
private theorem n827_0_0j9 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_0_0v (by simp) n827_0_0t9
private theorem n827_1_0j6 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨473,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes70) n827_1_0v (fun _ => activeSpan70) n827_1_0t6
private theorem n827_2_0j5 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨60497,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_2_0v (by simp) n827_2_0t5
private theorem n827_2_1j5 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨60497,172800,by decide,by decide⟩ : ℚ) (⟨473,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_2_1v (by simp) n827_2_1t5
private theorem n827_1_0j5 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨473,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n827_2_0j5 n827_2_1j5
private theorem n827_1_1j5 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨473,1350,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n827_1_1v (by simp) n827_1_1t5
private theorem n827_1_1j6 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨473,1350,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes70) n827_1_1v (fun _ => activeSpan70) n827_1_1t6
private theorem n827_0_0j5 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n827_1_0j5 n827_1_1j5
private theorem n827_0_0j6 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n827_1_0j6 n827_1_1j6
private theorem n827_0_0j4 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion77.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue827_valid endpointValue828_valid endpointPass827_4
private theorem n827_0_0j10 : SpanFeatureComponent (atomOwner ⟨827,by decide⟩) 70 (⟨7,20,by decide,by decide⟩ : ℚ) (⟨1897,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion297.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue827_valid endpointValue828_valid endpointPass827_10
theorem atomReplay827 : Numerics.SpanFeatureBounds (atomOwner ⟨827,by decide⟩) (atomSpan ⟨827,by decide⟩) (atomLeft ⟨827,by decide⟩) (atomRight ⟨827,by decide⟩) := by
  have hs : atomSpan ⟨827,by decide⟩ = 70 := by decide +kernel
  have hl : atomLeft ⟨827,by decide⟩ = (⟨7,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨827,by decide⟩ = (⟨1897,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n827_0_0j0
  · exact n827_0_0j1
  · exact n827_0_0j2
  · exact n827_0_0j3
  · exact n827_0_0j4
  · exact n827_0_0j5
  · exact n827_0_0j6
  · exact n827_0_0j7
  · exact n827_0_0j8
  · exact n827_0_0j9
  · exact n827_0_0j10
private theorem n828_0_0j0 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t0
private theorem n828_0_0j1 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t1
private theorem n828_0_0j2 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t2
private theorem n828_0_0j3 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t3
private theorem n828_0_0j7 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t7
private theorem n828_0_0j8 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t8
private theorem n828_0_0j9 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_0_0v (by simp) n828_0_0t9
private theorem n828_1_0j6 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨141,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes70) n828_1_0v (fun _ => activeSpan70) n828_1_0t6
private theorem n828_2_0j5 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨12161,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_2_0v (by simp) n828_2_0t5
private theorem n828_2_1j5 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨12161,34560,by decide,by decide⟩ : ℚ) (⟨141,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_2_1v (by simp) n828_2_1t5
private theorem n828_1_0j5 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨141,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n828_2_0j5 n828_2_1j5
private theorem n828_1_1j5 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨141,400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n828_1_1v (by simp) n828_1_1t5
private theorem n828_1_1j6 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨141,400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes70) n828_1_1v (fun _ => activeSpan70) n828_1_1t6
private theorem n828_0_0j5 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n828_1_0j5 n828_1_1j5
private theorem n828_0_0j6 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n828_1_0j6 n828_1_1j6
private theorem n828_0_0j4 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion77.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue828_valid endpointValue829_valid endpointPass828_4
private theorem n828_0_0j10 : SpanFeatureComponent (atomOwner ⟨828,by decide⟩) 70 (⟨1897,5400,by decide,by decide⟩ : ℚ) (⟨191,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion297.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue828_valid endpointValue829_valid endpointPass828_10
theorem atomReplay828 : Numerics.SpanFeatureBounds (atomOwner ⟨828,by decide⟩) (atomSpan ⟨828,by decide⟩) (atomLeft ⟨828,by decide⟩) (atomRight ⟨828,by decide⟩) := by
  have hs : atomSpan ⟨828,by decide⟩ = 70 := by decide +kernel
  have hl : atomLeft ⟨828,by decide⟩ = (⟨1897,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨828,by decide⟩ = (⟨191,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n828_0_0j0
  · exact n828_0_0j1
  · exact n828_0_0j2
  · exact n828_0_0j3
  · exact n828_0_0j4
  · exact n828_0_0j5
  · exact n828_0_0j6
  · exact n828_0_0j7
  · exact n828_0_0j8
  · exact n828_0_0j9
  · exact n828_0_0j10
private theorem n829_0_0j0 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t0
private theorem n829_0_0j1 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t1
private theorem n829_0_0j2 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t2
private theorem n829_0_0j3 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t3
private theorem n829_0_0j7 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t7
private theorem n829_0_0j8 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t8
private theorem n829_0_0j9 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_0_0v (by simp) n829_0_0t9
private theorem n829_1_0j5 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨383,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_1_0v (by simp) n829_1_0t5
private theorem n829_1_0j6 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨383,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes70) n829_1_0v (fun _ => activeSpan70) n829_1_0t6
private theorem n829_1_1j5 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨383,1080,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n829_1_1v (by simp) n829_1_1t5
private theorem n829_1_1j6 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨383,1080,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes70) n829_1_1v (fun _ => activeSpan70) n829_1_1t6
private theorem n829_0_0j5 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n829_1_0j5 n829_1_1j5
private theorem n829_0_0j6 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n829_1_0j6 n829_1_1j6
private theorem n829_0_0j4 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion77.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue829_valid endpointValue830_valid endpointPass829_4
private theorem n829_0_0j10 : SpanFeatureComponent (atomOwner ⟨829,by decide⟩) 70 (⟨191,540,by decide,by decide⟩ : ℚ) (⟨71,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion297.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue829_valid endpointValue830_valid endpointPass829_10
theorem atomReplay829 : Numerics.SpanFeatureBounds (atomOwner ⟨829,by decide⟩) (atomSpan ⟨829,by decide⟩) (atomLeft ⟨829,by decide⟩) (atomRight ⟨829,by decide⟩) := by
  have hs : atomSpan ⟨829,by decide⟩ = 70 := by decide +kernel
  have hl : atomLeft ⟨829,by decide⟩ = (⟨191,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨829,by decide⟩ = (⟨71,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n829_0_0j0
  · exact n829_0_0j1
  · exact n829_0_0j2
  · exact n829_0_0j3
  · exact n829_0_0j4
  · exact n829_0_0j5
  · exact n829_0_0j6
  · exact n829_0_0j7
  · exact n829_0_0j8
  · exact n829_0_0j9
  · exact n829_0_0j10
private theorem n830_0_0j0 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t0
private theorem n830_0_0j1 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t1
private theorem n830_0_0j2 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t2
private theorem n830_0_0j3 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t3
private theorem n830_0_0j7 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t7
private theorem n830_0_0j8 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t8
private theorem n830_0_0j9 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_0_0v (by simp) n830_0_0t9
private theorem n830_1_0j6 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨1919,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes71) n830_1_0v (fun _ => activeSpan71) n830_1_0t6
private theorem n830_2_0j5 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨61361,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_2_0v (by simp) n830_2_0t5
private theorem n830_2_1j5 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨61361,172800,by decide,by decide⟩ : ℚ) (⟨1919,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_2_1v (by simp) n830_2_1t5
private theorem n830_1_0j5 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨1919,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n830_2_0j5 n830_2_1j5
private theorem n830_1_1j5 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨1919,5400,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n830_1_1v (by simp) n830_1_1t5
private theorem n830_1_1j6 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨1919,5400,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes71) n830_1_1v (fun _ => activeSpan71) n830_1_1t6
private theorem n830_0_0j5 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n830_1_0j5 n830_1_1j5
private theorem n830_0_0j6 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n830_1_0j6 n830_1_1j6
private theorem n830_0_0j4 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion78.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue830_valid endpointValue831_valid endpointPass830_4
private theorem n830_0_0j10 : SpanFeatureComponent (atomOwner ⟨830,by decide⟩) 71 (⟨71,200,by decide,by decide⟩ : ℚ) (⟨481,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion298.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue830_valid endpointValue831_valid endpointPass830_10
theorem atomReplay830 : Numerics.SpanFeatureBounds (atomOwner ⟨830,by decide⟩) (atomSpan ⟨830,by decide⟩) (atomLeft ⟨830,by decide⟩) (atomRight ⟨830,by decide⟩) := by
  have hs : atomSpan ⟨830,by decide⟩ = 71 := by decide +kernel
  have hl : atomLeft ⟨830,by decide⟩ = (⟨71,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨830,by decide⟩ = (⟨481,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n830_0_0j0
  · exact n830_0_0j1
  · exact n830_0_0j2
  · exact n830_0_0j3
  · exact n830_0_0j4
  · exact n830_0_0j5
  · exact n830_0_0j6
  · exact n830_0_0j7
  · exact n830_0_0j8
  · exact n830_0_0j9
  · exact n830_0_0j10
private theorem n831_0_0j0 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t0
private theorem n831_0_0j1 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t1
private theorem n831_0_0j2 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t2
private theorem n831_0_0j3 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t3
private theorem n831_0_0j6 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes71) n831_0_0v (fun _ => activeSpan71) n831_0_0t6
private theorem n831_0_0j7 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t7
private theorem n831_0_0j8 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t8
private theorem n831_0_0j9 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_0_0v (by simp) n831_0_0t9
private theorem n831_1_0j5 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨61669,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_1_0v (by simp) n831_1_0t5
private theorem n831_1_1j5 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨61669,172800,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n831_1_1v (by simp) n831_1_1t5
private theorem n831_0_0j5 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n831_1_0j5 n831_1_1j5
private theorem n831_0_0j4 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion78.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue831_valid endpointValue832_valid endpointPass831_4
private theorem n831_0_0j10 : SpanFeatureComponent (atomOwner ⟨831,by decide⟩) 71 (⟨481,1350,by decide,by decide⟩ : ℚ) (⟨143,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion298.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue831_valid endpointValue832_valid endpointPass831_10
theorem atomReplay831 : Numerics.SpanFeatureBounds (atomOwner ⟨831,by decide⟩) (atomSpan ⟨831,by decide⟩) (atomLeft ⟨831,by decide⟩) (atomRight ⟨831,by decide⟩) := by
  have hs : atomSpan ⟨831,by decide⟩ = 71 := by decide +kernel
  have hl : atomLeft ⟨831,by decide⟩ = (⟨481,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨831,by decide⟩ = (⟨143,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n831_0_0j0
  · exact n831_0_0j1
  · exact n831_0_0j2
  · exact n831_0_0j3
  · exact n831_0_0j4
  · exact n831_0_0j5
  · exact n831_0_0j6
  · exact n831_0_0j7
  · exact n831_0_0j8
  · exact n831_0_0j9
  · exact n831_0_0j10

theorem replayPart25 : CoversIndices AtomReplayed 800 832 := by
  refine coversIndices_of_fin (P := AtomReplayed) 800 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay800
  · intro h
    exact atomReplay801
  · intro h
    exact atomReplay802
  · intro h
    exact atomReplay803
  · intro h
    exact atomReplay804
  · intro h
    exact atomReplay805
  · intro h
    exact atomReplay806
  · intro h
    exact atomReplay807
  · intro h
    exact atomReplay808
  · intro h
    exact atomReplay809
  · intro h
    exact atomReplay810
  · intro h
    exact atomReplay811
  · intro h
    exact atomReplay812
  · intro h
    exact atomReplay813
  · intro h
    exact atomReplay814
  · intro h
    exact atomReplay815
  · intro h
    exact atomReplay816
  · intro h
    exact atomReplay817
  · intro h
    exact atomReplay818
  · intro h
    exact atomReplay819
  · intro h
    exact atomReplay820
  · intro h
    exact atomReplay821
  · intro h
    exact atomReplay822
  · intro h
    exact atomReplay823
  · intro h
    exact atomReplay824
  · intro h
    exact atomReplay825
  · intro h
    exact atomReplay826
  · intro h
    exact atomReplay827
  · intro h
    exact atomReplay828
  · intro h
    exact atomReplay829
  · intro h
    exact atomReplay830
  · intro h
    exact atomReplay831
end Frankl.CertificateFeature
