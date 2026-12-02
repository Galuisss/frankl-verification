import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part408
import Frankl.CertificateFeatureReplay.Part406
import Frankl.CertificateActiveSets.Part046
import Frankl.CertificateActiveSets.Part047
import Frankl.CertificateActiveSets.Part048
import Frankl.CertificateActiveSets.Part049
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part025
import Frankl.CertificateDerivativeRegions.Part026
import Frankl.CertificateDerivativeRegions.Part044
import Frankl.CertificateDerivativeRegions.Part045
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n13056_0_0j0 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t0
private theorem n13056_0_0j1 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t1
private theorem n13056_0_0j2 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t2
private theorem n13056_0_0j3 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t3
private theorem n13056_0_0j6 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes185) n13056_0_0v (fun _ => activeSpan185) n13056_0_0t6
private theorem n13056_0_0j7 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t7
private theorem n13056_0_0j8 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t8
private theorem n13056_0_0j9 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_0_0v (by simp) n13056_0_0t9
private theorem n13056_3_0j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨32033,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_3_0v (by simp) n13056_3_0t5
private theorem n13056_3_1j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨32033,34560,by decide,by decide⟩ : ℚ) (⟨371,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_3_1v (by simp) n13056_3_1t5
private theorem n13056_2_0j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨371,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13056_3_0j5 n13056_3_1j5
private theorem n13056_2_1j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨371,400,by decide,by decide⟩ : ℚ) (⟨1003,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_2_1v (by simp) n13056_2_1t5
private theorem n13056_1_0j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨1003,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13056_2_0j5 n13056_2_1j5
private theorem n13056_1_1j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨1003,1080,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13056_1_1v (by simp) n13056_1_1t5
private theorem n13056_0_0j5 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13056_1_0j5 n13056_1_1j5
private theorem n13056_0_0j4 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion200.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13056_valid endpointValue13057_valid endpointPass13056_4
private theorem n13056_0_0j10 : SpanFeatureComponent (atomOwner ⟨13056,by decide⟩) 185 (⟨2501,2700,by decide,by decide⟩ : ℚ) (⟨93,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion353.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13056_valid endpointValue13057_valid endpointPass13056_10
theorem atomReplay13056 : Numerics.SpanFeatureBounds (atomOwner ⟨13056,by decide⟩) (atomSpan ⟨13056,by decide⟩) (atomLeft ⟨13056,by decide⟩) (atomRight ⟨13056,by decide⟩) := by
  have hs : atomSpan ⟨13056,by decide⟩ = 185 := by decide +kernel
  have hl : atomLeft ⟨13056,by decide⟩ = (⟨2501,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13056,by decide⟩ = (⟨93,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13056_0_0j0
  · exact n13056_0_0j1
  · exact n13056_0_0j2
  · exact n13056_0_0j3
  · exact n13056_0_0j4
  · exact n13056_0_0j5
  · exact n13056_0_0j6
  · exact n13056_0_0j7
  · exact n13056_0_0j8
  · exact n13056_0_0j9
  · exact n13056_0_0j10
private theorem n13057_0_0j0 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t0
private theorem n13057_0_0j1 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t1
private theorem n13057_0_0j2 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t2
private theorem n13057_0_0j3 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t3
private theorem n13057_0_0j5 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t5
private theorem n13057_0_0j6 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes186) n13057_0_0v (fun _ => activeSpan186) n13057_0_0t6
private theorem n13057_0_0j7 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t7
private theorem n13057_0_0j8 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t8
private theorem n13057_0_0j9 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13057_0_0v (by simp) n13057_0_0t9
private theorem n13057_0_0j4 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion201.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13057_valid endpointValue13058_valid endpointPass13057_4
private theorem n13057_0_0j10 : SpanFeatureComponent (atomOwner ⟨13057,by decide⟩) 186 (⟨93,100,by decide,by decide⟩ : ℚ) (⟨2521,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion354.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13057_valid endpointValue13058_valid endpointPass13057_10
theorem atomReplay13057 : Numerics.SpanFeatureBounds (atomOwner ⟨13057,by decide⟩) (atomSpan ⟨13057,by decide⟩) (atomLeft ⟨13057,by decide⟩) (atomRight ⟨13057,by decide⟩) := by
  have hs : atomSpan ⟨13057,by decide⟩ = 186 := by decide +kernel
  have hl : atomLeft ⟨13057,by decide⟩ = (⟨93,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13057,by decide⟩ = (⟨2521,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13057_0_0j0
  · exact n13057_0_0j1
  · exact n13057_0_0j2
  · exact n13057_0_0j3
  · exact n13057_0_0j4
  · exact n13057_0_0j5
  · exact n13057_0_0j6
  · exact n13057_0_0j7
  · exact n13057_0_0j8
  · exact n13057_0_0j9
  · exact n13057_0_0j10
private theorem n13058_0_0j0 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t0
private theorem n13058_0_0j1 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t1
private theorem n13058_0_0j2 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t2
private theorem n13058_0_0j3 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t3
private theorem n13058_0_0j6 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes186) n13058_0_0v (fun _ => activeSpan186) n13058_0_0t6
private theorem n13058_0_0j7 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t7
private theorem n13058_0_0j8 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t8
private theorem n13058_0_0j9 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_0_0v (by simp) n13058_0_0t9
private theorem n13058_2_0j5 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨5979,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_2_0v (by simp) n13058_2_0t5
private theorem n13058_2_1j5 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨5979,6400,by decide,by decide⟩ : ℚ) (⟨5047,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_2_1v (by simp) n13058_2_1t5
private theorem n13058_1_0j5 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨5047,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13058_2_0j5 n13058_2_1j5
private theorem n13058_1_1j5 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨5047,5400,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13058_1_1v (by simp) n13058_1_1t5
private theorem n13058_0_0j5 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13058_1_0j5 n13058_1_1j5
private theorem n13058_0_0j4 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion201.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13058_valid endpointValue13059_valid endpointPass13058_4
private theorem n13058_0_0j10 : SpanFeatureComponent (atomOwner ⟨13058,by decide⟩) 186 (⟨2521,2700,by decide,by decide⟩ : ℚ) (⟨187,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion354.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13058_valid endpointValue13059_valid endpointPass13058_10
theorem atomReplay13058 : Numerics.SpanFeatureBounds (atomOwner ⟨13058,by decide⟩) (atomSpan ⟨13058,by decide⟩) (atomLeft ⟨13058,by decide⟩) (atomRight ⟨13058,by decide⟩) := by
  have hs : atomSpan ⟨13058,by decide⟩ = 186 := by decide +kernel
  have hl : atomLeft ⟨13058,by decide⟩ = (⟨2521,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13058,by decide⟩ = (⟨187,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13058_0_0j0
  · exact n13058_0_0j1
  · exact n13058_0_0j2
  · exact n13058_0_0j3
  · exact n13058_0_0j4
  · exact n13058_0_0j5
  · exact n13058_0_0j6
  · exact n13058_0_0j7
  · exact n13058_0_0j8
  · exact n13058_0_0j9
  · exact n13058_0_0j10
private theorem n13059_0_0j0 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t0
private theorem n13059_0_0j1 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t1
private theorem n13059_0_0j2 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t2
private theorem n13059_0_0j3 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t3
private theorem n13059_0_0j5 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t5
private theorem n13059_0_0j6 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes187) n13059_0_0v (fun _ => activeSpan187) n13059_0_0t6
private theorem n13059_0_0j7 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t7
private theorem n13059_0_0j8 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t8
private theorem n13059_0_0j9 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13059_0_0v (by simp) n13059_0_0t9
private theorem n13059_0_0j4 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion202.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13059_valid endpointValue13060_valid endpointPass13059_4
private theorem n13059_0_0j10 : SpanFeatureComponent (atomOwner ⟨13059,by decide⟩) 187 (⟨187,200,by decide,by decide⟩ : ℚ) (⟨47,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion355.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13059_valid endpointValue13060_valid endpointPass13059_10
theorem atomReplay13059 : Numerics.SpanFeatureBounds (atomOwner ⟨13059,by decide⟩) (atomSpan ⟨13059,by decide⟩) (atomLeft ⟨13059,by decide⟩) (atomRight ⟨13059,by decide⟩) := by
  have hs : atomSpan ⟨13059,by decide⟩ = 187 := by decide +kernel
  have hl : atomLeft ⟨13059,by decide⟩ = (⟨187,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13059,by decide⟩ = (⟨47,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13059_0_0j0
  · exact n13059_0_0j1
  · exact n13059_0_0j2
  · exact n13059_0_0j3
  · exact n13059_0_0j4
  · exact n13059_0_0j5
  · exact n13059_0_0j6
  · exact n13059_0_0j7
  · exact n13059_0_0j8
  · exact n13059_0_0j9
  · exact n13059_0_0j10
private theorem n13060_0_0j0 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t0
private theorem n13060_0_0j1 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t1
private theorem n13060_0_0j2 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t2
private theorem n13060_0_0j3 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t3
private theorem n13060_0_0j6 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes188) n13060_0_0v (fun _ => activeSpan188) n13060_0_0t6
private theorem n13060_0_0j7 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t7
private theorem n13060_0_0j8 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t8
private theorem n13060_0_0j9 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_0_0v (by simp) n13060_0_0t9
private theorem n13060_3_0j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨48139,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_3_0v (by simp) n13060_3_0t5
private theorem n13060_3_1j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨48139,51200,by decide,by decide⟩ : ℚ) (⟨6021,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_3_1v (by simp) n13060_3_1t5
private theorem n13060_2_0j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨6021,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13060_3_0j5 n13060_3_1j5
private theorem n13060_2_1j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨6021,6400,by decide,by decide⟩ : ℚ) (⟨377,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_2_1v (by simp) n13060_2_1t5
private theorem n13060_1_0j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨377,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13060_2_0j5 n13060_2_1j5
private theorem n13060_1_1j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨377,400,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13060_1_1v (by simp) n13060_1_1t5
private theorem n13060_0_0j5 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13060_1_0j5 n13060_1_1j5
private theorem n13060_0_0j4 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion203.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13060_valid endpointValue13061_valid endpointPass13060_4
private theorem n13060_0_0j10 : SpanFeatureComponent (atomOwner ⟨13060,by decide⟩) 188 (⟨47,50,by decide,by decide⟩ : ℚ) (⟨189,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion356.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13060_valid endpointValue13061_valid endpointPass13060_10
theorem atomReplay13060 : Numerics.SpanFeatureBounds (atomOwner ⟨13060,by decide⟩) (atomSpan ⟨13060,by decide⟩) (atomLeft ⟨13060,by decide⟩) (atomRight ⟨13060,by decide⟩) := by
  have hs : atomSpan ⟨13060,by decide⟩ = 188 := by decide +kernel
  have hl : atomLeft ⟨13060,by decide⟩ = (⟨47,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13060,by decide⟩ = (⟨189,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13060_0_0j0
  · exact n13060_0_0j1
  · exact n13060_0_0j2
  · exact n13060_0_0j3
  · exact n13060_0_0j4
  · exact n13060_0_0j5
  · exact n13060_0_0j6
  · exact n13060_0_0j7
  · exact n13060_0_0j8
  · exact n13060_0_0j9
  · exact n13060_0_0j10
private theorem n13061_0_0j0 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t0
private theorem n13061_0_0j1 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t1
private theorem n13061_0_0j2 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t2
private theorem n13061_0_0j3 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t3
private theorem n13061_0_0j5 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t5
private theorem n13061_0_0j6 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes189) n13061_0_0v (fun _ => activeSpan189) n13061_0_0t6
private theorem n13061_0_0j7 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t7
private theorem n13061_0_0j8 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t8
private theorem n13061_0_0j9 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13061_0_0v (by simp) n13061_0_0t9
private theorem n13061_0_0j4 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion204.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13061_valid endpointValue13062_valid endpointPass13061_4
private theorem n13061_0_0j10 : SpanFeatureComponent (atomOwner ⟨13061,by decide⟩) 189 (⟨189,200,by decide,by decide⟩ : ℚ) (⟨511,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion357.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13061_valid endpointValue13062_valid endpointPass13061_10
theorem atomReplay13061 : Numerics.SpanFeatureBounds (atomOwner ⟨13061,by decide⟩) (atomSpan ⟨13061,by decide⟩) (atomLeft ⟨13061,by decide⟩) (atomRight ⟨13061,by decide⟩) := by
  have hs : atomSpan ⟨13061,by decide⟩ = 189 := by decide +kernel
  have hl : atomLeft ⟨13061,by decide⟩ = (⟨189,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13061,by decide⟩ = (⟨511,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13061_0_0j0
  · exact n13061_0_0j1
  · exact n13061_0_0j2
  · exact n13061_0_0j3
  · exact n13061_0_0j4
  · exact n13061_0_0j5
  · exact n13061_0_0j6
  · exact n13061_0_0j7
  · exact n13061_0_0j8
  · exact n13061_0_0j9
  · exact n13061_0_0j10
private theorem n13062_0_0j0 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t0
private theorem n13062_0_0j1 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t1
private theorem n13062_0_0j2 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t2
private theorem n13062_0_0j3 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t3
private theorem n13062_0_0j5 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t5
private theorem n13062_0_0j6 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes189) n13062_0_0v (fun _ => activeSpan189) n13062_0_0t6
private theorem n13062_0_0j7 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t7
private theorem n13062_0_0j8 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t8
private theorem n13062_0_0j9 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_0_0v (by simp) n13062_0_0t9
private theorem n13062_6_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨3101053,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_0v (by simp) n13062_6_0t10
private theorem n13062_6_1j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3101053,3276800,by decide,by decide⟩ : ℚ) (⟨10466839,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_1v (by simp) n13062_6_1t10
private theorem n13062_5_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨10466839,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_0j10 n13062_6_1j10
private theorem n13062_6_2j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10466839,11059200,by decide,by decide⟩ : ℚ) (⟨83741077,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_2v (by simp) n13062_6_2t10
private theorem n13062_6_3j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83741077,88473600,by decide,by decide⟩ : ℚ) (⟨9693,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_3v (by simp) n13062_6_3t10
private theorem n13062_5_1j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10466839,11059200,by decide,by decide⟩ : ℚ) (⟨9693,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_2j10 n13062_6_3j10
private theorem n13062_4_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨9693,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_0j10 n13062_5_1j10
private theorem n13062_6_4j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨9693,10240,by decide,by decide⟩ : ℚ) (⟨16750807,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_4v (by simp) n13062_6_4t10
private theorem n13062_6_5j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16750807,17694720,by decide,by decide⟩ : ℚ) (⟨10470077,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_5v (by simp) n13062_6_5t10
private theorem n13062_5_2j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨9693,10240,by decide,by decide⟩ : ℚ) (⟨10470077,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_4j10 n13062_6_5j10
private theorem n13062_6_6j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10470077,11059200,by decide,by decide⟩ : ℚ) (⟨3102491,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_6v (by simp) n13062_6_6t10
private theorem n13062_6_7j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3102491,3276800,by decide,by decide⟩ : ℚ) (⟨163621,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_7v (by simp) n13062_6_7t10
private theorem n13062_5_3j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10470077,11059200,by decide,by decide⟩ : ℚ) (⟨163621,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_6j10 n13062_6_7j10
private theorem n13062_4_1j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨9693,10240,by decide,by decide⟩ : ℚ) (⟨163621,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_2j10 n13062_5_3j10
private theorem n13062_3_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨163621,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_0j10 n13062_4_1j10
private theorem n13062_6_8j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨163621,172800,by decide,by decide⟩ : ℚ) (⟨16756139,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_8v (by simp) n13062_6_8t10
private theorem n13062_6_9j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16756139,17694720,by decide,by decide⟩ : ℚ) (⟨77581,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_9v (by simp) n13062_6_9t10
private theorem n13062_5_4j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨163621,172800,by decide,by decide⟩ : ℚ) (⟨77581,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_8j10 n13062_6_9j10
private theorem n13062_6_10j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77581,81920,by decide,by decide⟩ : ℚ) (⟨83794301,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_10v (by simp) n13062_6_10t10
private theorem n13062_7_22j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83794301,88473600,by decide,by decide⟩ : ℚ) (⟨4965791,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_22v (by simp) n13062_7_22t10
private theorem n13062_7_23j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4965791,5242880,by decide,by decide⟩ : ℚ) (⟨1309393,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_23v (by simp) n13062_7_23t10
private theorem n13062_6_11j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83794301,88473600,by decide,by decide⟩ : ℚ) (⟨1309393,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_22j10 n13062_7_23j10
private theorem n13062_5_5j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77581,81920,by decide,by decide⟩ : ℚ) (⟨1309393,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_10j10 n13062_6_11j10
private theorem n13062_4_2j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨163621,172800,by decide,by decide⟩ : ℚ) (⟨1309393,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_4j10 n13062_5_5j10
private theorem n13062_7_24j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1309393,1382400,by decide,by decide⟩ : ℚ) (⟨134087339,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_24v (by simp) n13062_7_24t10
private theorem n13062_7_25j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134087339,141557760,by decide,by decide⟩ : ℚ) (⟨3104001,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_25v (by simp) n13062_7_25t10
private theorem n13062_6_12j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1309393,1382400,by decide,by decide⟩ : ℚ) (⟨3104001,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_24j10 n13062_7_25j10
private theorem n13062_7_26j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3104001,3276800,by decide,by decide⟩ : ℚ) (⟨670491773,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_26v (by simp) n13062_7_26t10
private theorem n13062_7_27j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨670491773,707788800,by decide,by decide⟩ : ℚ) (⟨2095373,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_27v (by simp) n13062_7_27t10
private theorem n13062_6_13j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3104001,3276800,by decide,by decide⟩ : ℚ) (⟨2095373,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_26j10 n13062_7_27j10
private theorem n13062_5_6j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1309393,1382400,by decide,by decide⟩ : ℚ) (⟨2095373,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_12j10 n13062_6_13j10
private theorem n13062_7_28j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2095373,2211840,by decide,by decide⟩ : ℚ) (⟨24835073,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_28v (by simp) n13062_7_28t10
private theorem n13062_7_29j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24835073,26214400,by decide,by decide⟩ : ℚ) (⟨3352873,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_29v (by simp) n13062_7_29t10
private theorem n13062_6_14j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2095373,2211840,by decide,by decide⟩ : ℚ) (⟨3352873,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_28j10 n13062_7_29j10
private theorem n13062_7_30j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3352873,3538944,by decide,by decide⟩ : ℚ) (⟨670602241,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_30v (by simp) n13062_7_30t10
private theorem n13062_7_31j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨670602241,707788800,by decide,by decide⟩ : ℚ) (⟨379,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_31v (by simp) n13062_7_31t10
private theorem n13062_6_15j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3352873,3538944,by decide,by decide⟩ : ℚ) (⟨379,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_30j10 n13062_7_31j10
private theorem n13062_5_7j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2095373,2211840,by decide,by decide⟩ : ℚ) (⟨379,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_14j10 n13062_6_15j10
private theorem n13062_4_3j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1309393,1382400,by decide,by decide⟩ : ℚ) (⟨379,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_6j10 n13062_5_7j10
private theorem n13062_3_1j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨163621,172800,by decide,by decide⟩ : ℚ) (⟨379,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_2j10 n13062_4_3j10
private theorem n13062_2_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨379,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_3_0j10 n13062_3_1j10
private theorem n13062_7_32j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨379,400,by decide,by decide⟩ : ℚ) (⟨134131507,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_32v (by simp) n13062_7_32t10
private theorem n13062_7_33j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134131507,141557760,by decide,by decide⟩ : ℚ) (⟨83835647,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_33v (by simp) n13062_7_33t10
private theorem n13062_6_16j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨379,400,by decide,by decide⟩ : ℚ) (⟨83835647,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_32j10 n13062_7_33j10
private theorem n13062_7_34j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83835647,88473600,by decide,by decide⟩ : ℚ) (⟨4968243,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_34v (by simp) n13062_7_34t10
private theorem n13062_7_35j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4968243,5242880,by decide,by decide⟩ : ℚ) (⟨10480319,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_35v (by simp) n13062_7_35t10
private theorem n13062_6_17j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83835647,88473600,by decide,by decide⟩ : ℚ) (⟨10480319,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_34j10 n13062_7_35j10
private theorem n13062_5_8j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨379,400,by decide,by decide⟩ : ℚ) (⟨10480319,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_16j10 n13062_6_17j10
private theorem n13062_7_36j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10480319,11059200,by decide,by decide⟩ : ℚ) (⟨670768003,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_36v (by simp) n13062_7_36t10
private theorem n13062_8_74j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨670768003,707788800,by decide,by decide⟩ : ℚ) (⟨1073250857,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_74v (by simp) n13062_8_74t10
private theorem n13062_8_75j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1073250857,1132462080,by decide,by decide⟩ : ℚ) (⟨621107,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_75v (by simp) n13062_8_75t10
private theorem n13062_7_37j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨670768003,707788800,by decide,by decide⟩ : ℚ) (⟨621107,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_74j10 n13062_8_75j10
private theorem n13062_6_18j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10480319,11059200,by decide,by decide⟩ : ℚ) (⟨621107,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_36j10 n13062_7_37j10
private theorem n13062_8_76j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨621107,655360,by decide,by decide⟩ : ℚ) (⟨5366474603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_76v (by simp) n13062_8_76t10
private theorem n13062_8_77j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5366474603,5662310400,by decide,by decide⟩ : ℚ) (⟨670823081,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_77v (by simp) n13062_8_77t10
private theorem n13062_7_38j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨621107,655360,by decide,by decide⟩ : ℚ) (⟨670823081,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_76j10 n13062_8_77j10
private theorem n13062_8_78j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨670823081,707788800,by decide,by decide⟩ : ℚ) (⟨198766467,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_78v (by simp) n13062_8_78t10
private theorem n13062_8_79j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198766467,209715200,by decide,by decide⟩ : ℚ) (⟨262051,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_79v (by simp) n13062_8_79t10
private theorem n13062_7_39j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨670823081,707788800,by decide,by decide⟩ : ℚ) (⟨262051,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_78j10 n13062_8_79j10
private theorem n13062_6_19j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨621107,655360,by decide,by decide⟩ : ℚ) (⟨262051,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_38j10 n13062_7_39j10
private theorem n13062_5_9j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10480319,11059200,by decide,by decide⟩ : ℚ) (⟨262051,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_18j10 n13062_6_19j10
private theorem n13062_4_4j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨379,400,by decide,by decide⟩ : ℚ) (⟨262051,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_8j10 n13062_5_9j10
private theorem n13062_8_80j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262051,276480,by decide,by decide⟩ : ℚ) (⟨1073382851,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_80v (by simp) n13062_8_80t10
private theorem n13062_8_81j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1073382851,1132462080,by decide,by decide⟩ : ℚ) (⟨24847333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_81v (by simp) n13062_8_81t10
private theorem n13062_7_40j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262051,276480,by decide,by decide⟩ : ℚ) (⟨24847333,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_80j10 n13062_8_81j10
private theorem n13062_8_82j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24847333,26214400,by decide,by decide⟩ : ℚ) (⟨5367133493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_82v (by simp) n13062_8_82t10
private theorem n13062_8_83j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5367133493,5662310400,by decide,by decide⟩ : ℚ) (⟨83863171,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_83v (by simp) n13062_8_83t10
private theorem n13062_7_41j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24847333,26214400,by decide,by decide⟩ : ℚ) (⟨83863171,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_82j10 n13062_8_83j10
private theorem n13062_6_20j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262051,276480,by decide,by decide⟩ : ℚ) (⟨83863171,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_40j10 n13062_7_41j10
private theorem n13062_8_84j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83863171,88473600,by decide,by decide⟩ : ℚ) (⟨7951633,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_84v (by simp) n13062_8_84t10
private theorem n13062_8_85j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨7951633,8388608,by decide,by decide⟩ : ℚ) (⟨134186537,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_85v (by simp) n13062_8_85t10
private theorem n13062_7_42j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83863171,88473600,by decide,by decide⟩ : ℚ) (⟨134186537,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_84j10 n13062_8_85j10
private theorem n13062_8_86j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134186537,141557760,by decide,by decide⟩ : ℚ) (⟨5367570553,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_86v (by simp) n13062_8_86t10
private theorem n13062_8_87j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5367570553,5662310400,by decide,by decide⟩ : ℚ) (⟨388287,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_87v (by simp) n13062_8_87t10
private theorem n13062_7_43j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134186537,141557760,by decide,by decide⟩ : ℚ) (⟨388287,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_86j10 n13062_8_87j10
private theorem n13062_6_21j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83863171,88473600,by decide,by decide⟩ : ℚ) (⟨388287,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_42j10 n13062_7_43j10
private theorem n13062_5_10j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262051,276480,by decide,by decide⟩ : ℚ) (⟨388287,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_20j10 n13062_6_21j10
private theorem n13062_8_88j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388287,409600,by decide,by decide⟩ : ℚ) (⟨5367788279,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_88v (by simp) n13062_8_88t10
private theorem n13062_8_89j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5367788279,5662310400,by decide,by decide⟩ : ℚ) (⟨134197423,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_89v (by simp) n13062_8_89t10
private theorem n13062_7_44j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388287,409600,by decide,by decide⟩ : ℚ) (⟨134197423,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_88j10 n13062_8_89j10
private theorem n13062_8_90j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134197423,141557760,by decide,by decide⟩ : ℚ) (⟨39763003,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_90v (by simp) n13062_8_90t10
private theorem n13062_8_91j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39763003,41943040,by decide,by decide⟩ : ℚ) (⟨83876777,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_91v (by simp) n13062_8_91t10
private theorem n13062_7_45j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134197423,141557760,by decide,by decide⟩ : ℚ) (⟨83876777,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_90j10 n13062_8_91j10
private theorem n13062_6_22j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388287,409600,by decide,by decide⟩ : ℚ) (⟨83876777,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_44j10 n13062_7_45j10
private theorem n13062_8_92j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83876777,88473600,by decide,by decide⟩ : ℚ) (⟨5368221883,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_92v (by simp) n13062_8_92t10
private theorem n13062_8_93j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5368221883,5662310400,by decide,by decide⟩ : ℚ) (⟨24853379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_93v (by simp) n13062_8_93t10
private theorem n13062_7_46j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83876777,88473600,by decide,by decide⟩ : ℚ) (⟨24853379,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_92j10 n13062_8_93j10
private theorem n13062_8_94j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24853379,26214400,by decide,by decide⟩ : ℚ) (⟨1073687533,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_94v (by simp) n13062_8_94t10
private theorem n13062_8_95j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1073687533,1132462080,by decide,by decide⟩ : ℚ) (⟨32767,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_95v (by simp) n13062_8_95t10
private theorem n13062_7_47j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24853379,26214400,by decide,by decide⟩ : ℚ) (⟨32767,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_94j10 n13062_8_95j10
private theorem n13062_6_23j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83876777,88473600,by decide,by decide⟩ : ℚ) (⟨32767,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_46j10 n13062_7_47j10
private theorem n13062_5_11j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388287,409600,by decide,by decide⟩ : ℚ) (⟨32767,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_22j10 n13062_6_23j10
private theorem n13062_4_5j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262051,276480,by decide,by decide⟩ : ℚ) (⟨32767,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_10j10 n13062_5_11j10
private theorem n13062_3_2j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨379,400,by decide,by decide⟩ : ℚ) (⟨32767,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_4j10 n13062_4_5j10
private theorem n13062_8_96j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨32767,34560,by decide,by decide⟩ : ℚ) (⟨198838989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_96v (by simp) n13062_8_96t10
private theorem n13062_8_97j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198838989,209715200,by decide,by decide⟩ : ℚ) (⟨671094991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_97v (by simp) n13062_8_97t10
private theorem n13062_7_48j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨32767,34560,by decide,by decide⟩ : ℚ) (⟨671094991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_96j10 n13062_8_97j10
private theorem n13062_8_98j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671094991,707788800,by decide,by decide⟩ : ℚ) (⟨5368866949,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_98v (by simp) n13062_8_98t10
private theorem n13062_8_99j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5368866949,5662310400,by decide,by decide⟩ : ℚ) (⟨621409,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_99v (by simp) n13062_8_99t10
private theorem n13062_7_49j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671094991,707788800,by decide,by decide⟩ : ℚ) (⟨621409,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_98j10 n13062_8_99j10
private theorem n13062_6_24j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨32767,34560,by decide,by decide⟩ : ℚ) (⟨621409,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_48j10 n13062_7_49j10
private theorem n13062_8_100j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨621409,655360,by decide,by decide⟩ : ℚ) (⟨1073816071,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_100v (by simp) n13062_8_100t10
private theorem n13062_8_101j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1073816071,1132462080,by decide,by decide⟩ : ℚ) (⟨671148341,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_101v (by simp) n13062_8_101t10
private theorem n13062_7_50j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨621409,655360,by decide,by decide⟩ : ℚ) (⟨671148341,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_100j10 n13062_8_101j10
private theorem n13062_9_204j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671148341,707788800,by decide,by decide⟩ : ℚ) (⟨8590783727,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_204v (by simp) n13062_9_204t10
private theorem n13062_9_205j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8590783727,9059696640,by decide,by decide⟩ : ℚ) (⟨198862699,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_205v (by simp) n13062_9_205t10
private theorem n13062_8_102j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671148341,707788800,by decide,by decide⟩ : ℚ) (⟨198862699,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_204j10 n13062_9_205j10
private theorem n13062_9_206j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198862699,209715200,by decide,by decide⟩ : ℚ) (⟨8590953373,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_206v (by simp) n13062_9_206t10
private theorem n13062_9_207j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8590953373,9059696640,by decide,by decide⟩ : ℚ) (⟨10487107,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_207v (by simp) n13062_9_207t10
private theorem n13062_8_103j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198862699,209715200,by decide,by decide⟩ : ℚ) (⟨10487107,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_206j10 n13062_9_207j10
private theorem n13062_7_51j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671148341,707788800,by decide,by decide⟩ : ℚ) (⟨10487107,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_102j10 n13062_8_103j10
private theorem n13062_6_25j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨621409,655360,by decide,by decide⟩ : ℚ) (⟨10487107,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_50j10 n13062_7_51j10
private theorem n13062_5_12j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨32767,34560,by decide,by decide⟩ : ℚ) (⟨10487107,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_24j10 n13062_6_25j10
private theorem n13062_9_208j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10487107,11059200,by decide,by decide⟩ : ℚ) (⟨1590948637,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_208v (by simp) n13062_9_208t10
private theorem n13062_9_209j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1590948637,1677721600,by decide,by decide⟩ : ℚ) (⟨1073900891,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_209v (by simp) n13062_9_209t10
private theorem n13062_8_104j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10487107,11059200,by decide,by decide⟩ : ℚ) (⟨1073900891,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_208j10 n13062_9_209j10
private theorem n13062_9_210j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1073900891,1132462080,by decide,by decide⟩ : ℚ) (⟨42956457589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_210v (by simp) n13062_9_210t10
private theorem n13062_9_211j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42956457589,45298483200,by decide,by decide⟩ : ℚ) (⟨4971861,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_211v (by simp) n13062_9_211t10
private theorem n13062_8_105j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1073900891,1132462080,by decide,by decide⟩ : ℚ) (⟨4971861,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_210j10 n13062_9_211j10
private theorem n13062_7_52j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10487107,11059200,by decide,by decide⟩ : ℚ) (⟨4971861,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_104j10 n13062_8_105j10
private theorem n13062_9_212j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4971861,5242880,by decide,by decide⟩ : ℚ) (⟨42957299987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_212v (by simp) n13062_9_212t10
private theorem n13062_9_213j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42957299987,45298483200,by decide,by decide⟩ : ℚ) (⟨5369715053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_213v (by simp) n13062_9_213t10
private theorem n13062_8_106j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4971861,5242880,by decide,by decide⟩ : ℚ) (⟨5369715053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_212j10 n13062_9_213j10
private theorem n13062_9_214j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5369715053,5662310400,by decide,by decide⟩ : ℚ) (⟨318208447,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_214v (by simp) n13062_9_214t10
private theorem n13062_9_215j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318208447,335544320,by decide,by decide⟩ : ℚ) (⟨83903437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_215v (by simp) n13062_9_215t10
private theorem n13062_8_107j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5369715053,5662310400,by decide,by decide⟩ : ℚ) (⟨83903437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_214j10 n13062_9_215j10
private theorem n13062_7_53j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4971861,5242880,by decide,by decide⟩ : ℚ) (⟨83903437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_106j10 n13062_8_107j10
private theorem n13062_6_26j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10487107,11059200,by decide,by decide⟩ : ℚ) (⟨83903437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_52j10 n13062_7_53j10
private theorem n13062_9_216j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83903437,88473600,by decide,by decide⟩ : ℚ) (⟨8591795723,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_216v (by simp) n13062_9_216t10
private theorem n13062_9_217j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8591795723,9059696640,by decide,by decide⟩ : ℚ) (⟨198886097,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_217v (by simp) n13062_9_217t10
private theorem n13062_8_108j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83903437,88473600,by decide,by decide⟩ : ℚ) (⟨198886097,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_216j10 n13062_9_217j10
private theorem n13062_9_218j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198886097,209715200,by decide,by decide⟩ : ℚ) (⟨42959814749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_218v (by simp) n13062_9_218t10
private theorem n13062_9_219j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42959814749,45298483200,by decide,by decide⟩ : ℚ) (⟨26850145,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_219v (by simp) n13062_9_219t10
private theorem n13062_8_109j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198886097,209715200,by decide,by decide⟩ : ℚ) (⟨26850145,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_218j10 n13062_9_219j10
private theorem n13062_7_54j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83903437,88473600,by decide,by decide⟩ : ℚ) (⟨26850145,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_108j10 n13062_8_109j10
private theorem n13062_9_220j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨26850145,28311552,by decide,by decide⟩ : ℚ) (⟨1591135137,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_220v (by simp) n13062_9_220t10
private theorem n13062_9_221j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1591135137,1677721600,by decide,by decide⟩ : ℚ) (⟨1074026621,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_221v (by simp) n13062_9_221t10
private theorem n13062_8_110j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨26850145,28311552,by decide,by decide⟩ : ℚ) (⟨1074026621,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_220j10 n13062_9_221j10
private theorem n13062_9_222j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074026621,1132462080,by decide,by decide⟩ : ℚ) (⟨42961480417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_222v (by simp) n13062_9_222t10
private theorem n13062_9_223j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42961480417,45298483200,by decide,by decide⟩ : ℚ) (⟨48559,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_223v (by simp) n13062_9_223t10
private theorem n13062_8_111j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074026621,1132462080,by decide,by decide⟩ : ℚ) (⟨48559,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_222j10 n13062_9_223j10
private theorem n13062_7_55j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨26850145,28311552,by decide,by decide⟩ : ℚ) (⟨48559,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_110j10 n13062_8_111j10
private theorem n13062_6_27j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83903437,88473600,by decide,by decide⟩ : ℚ) (⟨48559,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_54j10 n13062_7_55j10
private theorem n13062_5_13j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10487107,11059200,by decide,by decide⟩ : ℚ) (⟨48559,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_26j10 n13062_6_27j10
private theorem n13062_4_6j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨32767,34560,by decide,by decide⟩ : ℚ) (⟨48559,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_12j10 n13062_5_13j10
private theorem n13062_9_224j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48559,51200,by decide,by decide⟩ : ℚ) (⟨8592461971,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_224v (by simp) n13062_9_224t10
private theorem n13062_9_225j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8592461971,9059696640,by decide,by decide⟩ : ℚ) (⟨5370340463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_225v (by simp) n13062_9_225t10
private theorem n13062_8_112j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48559,51200,by decide,by decide⟩ : ℚ) (⟨5370340463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_224j10 n13062_9_225j10
private theorem n13062_9_226j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5370340463,5662310400,by decide,by decide⟩ : ℚ) (⟨318245459,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_226v (by simp) n13062_9_226t10
private theorem n13062_9_227j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318245459,335544320,by decide,by decide⟩ : ℚ) (⟨671305463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_227v (by simp) n13062_9_227t10
private theorem n13062_8_113j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5370340463,5662310400,by decide,by decide⟩ : ℚ) (⟨671305463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_226j10 n13062_9_227j10
private theorem n13062_7_56j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48559,51200,by decide,by decide⟩ : ℚ) (⟨671305463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_112j10 n13062_8_113j10
private theorem n13062_9_228j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671305463,707788800,by decide,by decide⟩ : ℚ) (⟨42963961699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_228v (by simp) n13062_9_228t10
private theorem n13062_9_229j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42963961699,45298483200,by decide,by decide⟩ : ℚ) (⟨39781827,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_229v (by simp) n13062_9_229t10
private theorem n13062_8_114j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671305463,707788800,by decide,by decide⟩ : ℚ) (⟨39781827,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_228j10 n13062_9_229j10
private theorem n13062_9_230j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39781827,41943040,by decide,by decide⟩ : ℚ) (⟨42964784009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_230v (by simp) n13062_9_230t10
private theorem n13062_9_231j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42964784009,45298483200,by decide,by decide⟩ : ℚ) (⟨16783279,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_231v (by simp) n13062_9_231t10
private theorem n13062_8_115j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39781827,41943040,by decide,by decide⟩ : ℚ) (⟨16783279,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_230j10 n13062_9_231j10
private theorem n13062_7_57j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671305463,707788800,by decide,by decide⟩ : ℚ) (⟨16783279,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_114j10 n13062_8_115j10
private theorem n13062_6_28j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48559,51200,by decide,by decide⟩ : ℚ) (⟨16783279,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_56j10 n13062_7_57j10
private theorem n13062_9_232j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16783279,17694720,by decide,by decide⟩ : ℚ) (⟨1591318661,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_232v (by simp) n13062_9_232t10
private theorem n13062_9_233j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1591318661,1677721600,by decide,by decide⟩ : ℚ) (⟨5370751603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_233v (by simp) n13062_9_233t10
private theorem n13062_8_116j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16783279,17694720,by decide,by decide⟩ : ℚ) (⟨5370751603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_232j10 n13062_9_233j10
private theorem n13062_9_234j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5370751603,5662310400,by decide,by decide⟩ : ℚ) (⟨8593284233,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_234v (by simp) n13062_9_234t10
private theorem n13062_9_235j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8593284233,9059696640,by decide,by decide⟩ : ℚ) (⟨24865063,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_235v (by simp) n13062_9_235t10
private theorem n13062_8_117j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5370751603,5662310400,by decide,by decide⟩ : ℚ) (⟨24865063,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_234j10 n13062_9_235j10
private theorem n13062_7_58j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16783279,17694720,by decide,by decide⟩ : ℚ) (⟨24865063,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_116j10 n13062_8_117j10
private theorem n13062_9_236j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24865063,26214400,by decide,by decide⟩ : ℚ) (⟨8593447183,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_236v (by simp) n13062_9_236t10
private theorem n13062_9_237j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8593447183,9059696640,by decide,by decide⟩ : ℚ) (⟨5370955289,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_237v (by simp) n13062_9_237t10
private theorem n13062_8_118j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24865063,26214400,by decide,by decide⟩ : ℚ) (⟨5370955289,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_236j10 n13062_9_237j10
private theorem n13062_9_238j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5370955289,5662310400,by decide,by decide⟩ : ℚ) (⟨1591409187,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_238v (by simp) n13062_9_238t10
private theorem n13062_9_239j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1591409187,1677721600,by decide,by decide⟩ : ℚ) (⟨2098069,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_239v (by simp) n13062_9_239t10
private theorem n13062_8_119j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5370955289,5662310400,by decide,by decide⟩ : ℚ) (⟨2098069,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_238j10 n13062_9_239j10
private theorem n13062_7_59j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24865063,26214400,by decide,by decide⟩ : ℚ) (⟨2098069,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_118j10 n13062_8_119j10
private theorem n13062_6_29j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16783279,17694720,by decide,by decide⟩ : ℚ) (⟨2098069,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_58j10 n13062_7_59j10
private theorem n13062_5_14j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48559,51200,by decide,by decide⟩ : ℚ) (⟨2098069,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_28j10 n13062_6_29j10
private theorem n13062_9_240j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2098069,2211840,by decide,by decide⟩ : ℚ) (⟨42968857519,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_240v (by simp) n13062_9_240t10
private theorem n13062_9_241j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42968857519,45298483200,by decide,by decide⟩ : ℚ) (⟨39786353,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_241v (by simp) n13062_9_241t10
private theorem n13062_8_120j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2098069,2211840,by decide,by decide⟩ : ℚ) (⟨39786353,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_240j10 n13062_9_241j10
private theorem n13062_9_242j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39786353,41943040,by decide,by decide⟩ : ℚ) (⟨42969664277,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_242v (by simp) n13062_9_242t10
private theorem n13062_9_243j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42969664277,45298483200,by decide,by decide⟩ : ℚ) (⟨671407291,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_243v (by simp) n13062_9_243t10
private theorem n13062_8_121j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39786353,41943040,by decide,by decide⟩ : ℚ) (⟨671407291,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_242j10 n13062_9_243j10
private theorem n13062_7_60j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2098069,2211840,by decide,by decide⟩ : ℚ) (⟨671407291,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_120j10 n13062_8_121j10
private theorem n13062_9_244j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671407291,707788800,by decide,by decide⟩ : ℚ) (⟨63659953,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_244v (by simp) n13062_9_244t10
private theorem n13062_9_245j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨63659953,67108864,by decide,by decide⟩ : ℚ) (⟨5371358653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_245v (by simp) n13062_9_245t10
private theorem n13062_8_122j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671407291,707788800,by decide,by decide⟩ : ℚ) (⟨5371358653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_244j10 n13062_9_245j10
private theorem n13062_9_246j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5371358653,5662310400,by decide,by decide⟩ : ℚ) (⟨8594253893,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_246v (by simp) n13062_9_246t10
private theorem n13062_9_247j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8594253893,9059696640,by decide,by decide⟩ : ℚ) (⟨3108483,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_247v (by simp) n13062_9_247t10
private theorem n13062_8_123j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5371358653,5662310400,by decide,by decide⟩ : ℚ) (⟨3108483,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_246j10 n13062_9_247j10
private theorem n13062_7_61j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671407291,707788800,by decide,by decide⟩ : ℚ) (⟨3108483,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_122j10 n13062_8_123j10
private theorem n13062_6_30j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2098069,2211840,by decide,by decide⟩ : ℚ) (⟨3108483,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_60j10 n13062_7_61j10
private theorem n13062_9_248j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3108483,3276800,by decide,by decide⟩ : ℚ) (⟨42972067799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_248v (by simp) n13062_9_248t10
private theorem n13062_9_249j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42972067799,45298483200,by decide,by decide⟩ : ℚ) (⟨1074311647,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_249v (by simp) n13062_9_249t10
private theorem n13062_8_124j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3108483,3276800,by decide,by decide⟩ : ℚ) (⟨1074311647,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_248j10 n13062_9_249j10
private theorem n13062_9_250j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074311647,1132462080,by decide,by decide⟩ : ℚ) (⟨1591587527,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_250v (by simp) n13062_9_250t10
private theorem n13062_9_251j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1591587527,1677721600,by decide,by decide⟩ : ℚ) (⟨134291437,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_251v (by simp) n13062_9_251t10
private theorem n13062_8_125j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074311647,1132462080,by decide,by decide⟩ : ℚ) (⟨134291437,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_250j10 n13062_9_251j10
private theorem n13062_7_62j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3108483,3276800,by decide,by decide⟩ : ℚ) (⟨134291437,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_124j10 n13062_8_125j10
private theorem n13062_9_252j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134291437,141557760,by decide,by decide⟩ : ℚ) (⟨42973655707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_252v (by simp) n13062_9_252t10
private theorem n13062_9_253j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42973655707,45298483200,by decide,by decide⟩ : ℚ) (⟨198953939,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_253v (by simp) n13062_9_253t10
private theorem n13062_8_126j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134291437,141557760,by decide,by decide⟩ : ℚ) (⟨198953939,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_252j10 n13062_9_253j10
private theorem n13062_9_254j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198953939,209715200,by decide,by decide⟩ : ℚ) (⟨8594889037,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_254v (by simp) n13062_9_254t10
private theorem n13062_9_255j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8594889037,9059696640,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_255v (by simp) n13062_9_255t10
private theorem n13062_8_127j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198953939,209715200,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_254j10 n13062_9_255j10
private theorem n13062_7_63j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134291437,141557760,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_126j10 n13062_8_127j10
private theorem n13062_6_31j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3108483,3276800,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_62j10 n13062_7_63j10
private theorem n13062_5_15j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2098069,2211840,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_30j10 n13062_6_31j10
private theorem n13062_4_7j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48559,51200,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_14j10 n13062_5_15j10
private theorem n13062_3_3j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨32767,34560,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_6j10 n13062_4_7j10
private theorem n13062_2_1j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨379,400,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_3_2j10 n13062_3_3j10
private theorem n13062_1_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨5123,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_2_0j10 n13062_2_1j10
private theorem n13062_9_256j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨318335049,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_256v (by simp) n13062_9_256t10
private theorem n13062_9_257j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318335049,335544320,by decide,by decide⟩ : ℚ) (⟨5371952959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_257v (by simp) n13062_9_257t10
private theorem n13062_8_128j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨5371952959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_256j10 n13062_9_257j10
private theorem n13062_9_258j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5371952959,5662310400,by decide,by decide⟩ : ℚ) (⟨42976014949,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_258v (by simp) n13062_9_258t10
private theorem n13062_9_259j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42976014949,45298483200,by decide,by decide⟩ : ℚ) (⟨4974121,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_259v (by simp) n13062_9_259t10
private theorem n13062_8_129j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5371952959,5662310400,by decide,by decide⟩ : ℚ) (⟨4974121,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_258j10 n13062_9_259j10
private theorem n13062_7_64j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨4974121,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_128j10 n13062_8_129j10
private theorem n13062_9_260j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4974121,5242880,by decide,by decide⟩ : ℚ) (⟨42976795139,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_260v (by simp) n13062_9_260t10
private theorem n13062_9_261j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42976795139,45298483200,by decide,by decide⟩ : ℚ) (⟨1074429601,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_261v (by simp) n13062_9_261t10
private theorem n13062_8_130j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4974121,5242880,by decide,by decide⟩ : ℚ) (⟨1074429601,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_260j10 n13062_9_261j10
private theorem n13062_9_262j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074429601,1132462080,by decide,by decide⟩ : ℚ) (⟨1591761931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_262v (by simp) n13062_9_262t10
private theorem n13062_9_263j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1591761931,1677721600,by decide,by decide⟩ : ℚ) (⟨83941327,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_263v (by simp) n13062_9_263t10
private theorem n13062_8_131j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074429601,1132462080,by decide,by decide⟩ : ℚ) (⟨83941327,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_262j10 n13062_9_263j10
private theorem n13062_7_65j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4974121,5242880,by decide,by decide⟩ : ℚ) (⟨83941327,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_130j10 n13062_8_131j10
private theorem n13062_6_32j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨83941327,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_64j10 n13062_7_65j10
private theorem n13062_9_264j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83941327,88473600,by decide,by decide⟩ : ℚ) (⟨8595669179,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_264v (by simp) n13062_9_264t10
private theorem n13062_9_265j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8595669179,9059696640,by decide,by decide⟩ : ℚ) (⟨198975609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_265v (by simp) n13062_9_265t10
private theorem n13062_8_132j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83941327,88473600,by decide,by decide⟩ : ℚ) (⟨198975609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_264j10 n13062_9_265j10
private theorem n13062_9_266j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198975609,209715200,by decide,by decide⟩ : ℚ) (⟨8595823273,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_266v (by simp) n13062_9_266t10
private theorem n13062_9_267j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8595823273,9059696640,by decide,by decide⟩ : ℚ) (⟨671554693,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_267v (by simp) n13062_9_267t10
private theorem n13062_8_133j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198975609,209715200,by decide,by decide⟩ : ℚ) (⟨671554693,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_266j10 n13062_9_267j10
private theorem n13062_7_66j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83941327,88473600,by decide,by decide⟩ : ℚ) (⟨671554693,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_132j10 n13062_8_133j10
private theorem n13062_9_268j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671554693,707788800,by decide,by decide⟩ : ℚ) (⟨1591847537,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_268v (by simp) n13062_9_268t10
private theorem n13062_9_269j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1591847537,1677721600,by decide,by decide⟩ : ℚ) (⟨214901329,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_269v (by simp) n13062_9_269t10
private theorem n13062_8_134j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671554693,707788800,by decide,by decide⟩ : ℚ) (⟨214901329,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_268j10 n13062_9_269j10
private theorem n13062_9_270j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨214901329,226492416,by decide,by decide⟩ : ℚ) (⟨42980647249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_270v (by simp) n13062_9_270t10
private theorem n13062_9_271j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42980647249,45298483200,by decide,by decide⟩ : ℚ) (⟨77729,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_271v (by simp) n13062_9_271t10
private theorem n13062_8_135j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨214901329,226492416,by decide,by decide⟩ : ℚ) (⟨77729,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_270j10 n13062_9_271j10
private theorem n13062_7_67j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671554693,707788800,by decide,by decide⟩ : ℚ) (⟨77729,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_134j10 n13062_8_135j10
private theorem n13062_6_33j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83941327,88473600,by decide,by decide⟩ : ℚ) (⟨77729,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_66j10 n13062_7_67j10
private theorem n13062_5_16j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨77729,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_32j10 n13062_6_33j10
private theorem n13062_9_272j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77729,81920,by decide,by decide⟩ : ℚ) (⟨42981407567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_272v (by simp) n13062_9_272t10
private theorem n13062_9_273j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42981407567,45298483200,by decide,by decide⟩ : ℚ) (⟨5372723303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_273v (by simp) n13062_9_273t10
private theorem n13062_8_136j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77729,81920,by decide,by decide⟩ : ℚ) (⟨5372723303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_272j10 n13062_9_273j10
private theorem n13062_9_274j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5372723303,5662310400,by decide,by decide⟩ : ℚ) (⟨318386403,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_274v (by simp) n13062_9_274t10
private theorem n13062_9_275j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318386403,335544320,by decide,by decide⟩ : ℚ) (⟨671602211,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_275v (by simp) n13062_9_275t10
private theorem n13062_8_137j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5372723303,5662310400,by decide,by decide⟩ : ℚ) (⟨671602211,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_274j10 n13062_9_275j10
private theorem n13062_7_68j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77729,81920,by decide,by decide⟩ : ℚ) (⟨671602211,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_136j10 n13062_8_137j10
private theorem n13062_9_276j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671602211,707788800,by decide,by decide⟩ : ℚ) (⟨8596583543,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_276v (by simp) n13062_9_276t10
private theorem n13062_9_277j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8596583543,9059696640,by decide,by decide⟩ : ℚ) (⟨198996727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_277v (by simp) n13062_9_277t10
private theorem n13062_8_138j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671602211,707788800,by decide,by decide⟩ : ℚ) (⟨198996727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_276j10 n13062_9_277j10
private theorem n13062_9_278j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198996727,209715200,by decide,by decide⟩ : ℚ) (⟨42983667449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_278v (by simp) n13062_9_278t10
private theorem n13062_9_279j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42983667449,45298483200,by decide,by decide⟩ : ℚ) (⟨16790641,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_279v (by simp) n13062_9_279t10
private theorem n13062_8_139j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨198996727,209715200,by decide,by decide⟩ : ℚ) (⟨16790641,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_278j10 n13062_9_279j10
private theorem n13062_7_69j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671602211,707788800,by decide,by decide⟩ : ℚ) (⟨16790641,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_138j10 n13062_8_139j10
private theorem n13062_6_34j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77729,81920,by decide,by decide⟩ : ℚ) (⟨16790641,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_68j10 n13062_7_69j10
private theorem n13062_9_280j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16790641,17694720,by decide,by decide⟩ : ℚ) (⟨1592015317,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_280v (by simp) n13062_9_280t10
private theorem n13062_9_281j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592015317,1677721600,by decide,by decide⟩ : ℚ) (⟨1074619631,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_281v (by simp) n13062_9_281t10
private theorem n13062_8_140j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16790641,17694720,by decide,by decide⟩ : ℚ) (⟨1074619631,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_280j10 n13062_9_281j10
private theorem n13062_9_282j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074619631,1132462080,by decide,by decide⟩ : ℚ) (⟨42985155997,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_282v (by simp) n13062_9_282t10
private theorem n13062_9_283j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42985155997,45298483200,by decide,by decide⟩ : ℚ) (⟨24875883,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_283v (by simp) n13062_9_283t10
private theorem n13062_8_141j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074619631,1132462080,by decide,by decide⟩ : ℚ) (⟨24875883,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_282j10 n13062_9_283j10
private theorem n13062_7_70j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16790641,17694720,by decide,by decide⟩ : ℚ) (⟨24875883,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_140j10 n13062_8_141j10
private theorem n13062_9_284j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24875883,26214400,by decide,by decide⟩ : ℚ) (⟨8597178943,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_284v (by simp) n13062_9_284t10
private theorem n13062_9_285j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8597178943,9059696640,by decide,by decide⟩ : ℚ) (⟨5373282833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_285v (by simp) n13062_9_285t10
private theorem n13062_8_142j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24875883,26214400,by decide,by decide⟩ : ℚ) (⟨5373282833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_284j10 n13062_9_285j10
private theorem n13062_9_286j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5373282833,5662310400,by decide,by decide⟩ : ℚ) (⟨318419479,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_286v (by simp) n13062_9_286t10
private theorem n13062_9_287j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318419479,335544320,by decide,by decide⟩ : ℚ) (⟨1311859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_287v (by simp) n13062_9_287t10
private theorem n13062_8_143j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5373282833,5662310400,by decide,by decide⟩ : ℚ) (⟨1311859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_286j10 n13062_9_287j10
private theorem n13062_7_71j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24875883,26214400,by decide,by decide⟩ : ℚ) (⟨1311859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_142j10 n13062_8_143j10
private theorem n13062_6_35j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16790641,17694720,by decide,by decide⟩ : ℚ) (⟨1311859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_70j10 n13062_7_71j10
private theorem n13062_5_17j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨77729,81920,by decide,by decide⟩ : ℚ) (⟨1311859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_34j10 n13062_6_35j10
private theorem n13062_4_8j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨1311859,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_16j10 n13062_5_17j10
private theorem n13062_9_288j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1311859,1382400,by decide,by decide⟩ : ℚ) (⟨42987360799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_288v (by simp) n13062_9_288t10
private theorem n13062_9_289j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42987360799,45298483200,by decide,by decide⟩ : ℚ) (⟨39803449,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_289v (by simp) n13062_9_289t10
private theorem n13062_8_144j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1311859,1382400,by decide,by decide⟩ : ℚ) (⟨39803449,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_288j10 n13062_9_289j10
private theorem n13062_9_290j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39803449,41943040,by decide,by decide⟩ : ℚ) (⟨42988088069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_290v (by simp) n13062_9_290t10
private theorem n13062_9_291j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42988088069,45298483200,by decide,by decide⟩ : ℚ) (⟨134338907,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_291v (by simp) n13062_9_291t10
private theorem n13062_8_145j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39803449,41943040,by decide,by decide⟩ : ℚ) (⟨134338907,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_290j10 n13062_9_291j10
private theorem n13062_7_72j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1311859,1382400,by decide,by decide⟩ : ℚ) (⟨134338907,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_144j10 n13062_8_145j10
private theorem n13062_9_292j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134338907,141557760,by decide,by decide⟩ : ℚ) (⟨1592178201,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_292v (by simp) n13062_9_292t10
private theorem n13062_9_293j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592178201,1677721600,by decide,by decide⟩ : ℚ) (⟨5373646453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_293v (by simp) n13062_9_293t10
private theorem n13062_8_146j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134338907,141557760,by decide,by decide⟩ : ℚ) (⟨5373646453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_292j10 n13062_9_293j10
private theorem n13062_9_294j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5373646453,5662310400,by decide,by decide⟩ : ℚ) (⟨1719581233,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_294v (by simp) n13062_9_294t10
private theorem n13062_9_295j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1719581233,1811939328,by decide,by decide⟩ : ℚ) (⟨3109801,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_295v (by simp) n13062_9_295t10
private theorem n13062_8_147j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5373646453,5662310400,by decide,by decide⟩ : ℚ) (⟨3109801,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_294j10 n13062_9_295j10
private theorem n13062_7_73j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134338907,141557760,by decide,by decide⟩ : ℚ) (⟨3109801,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_146j10 n13062_8_147j10
private theorem n13062_6_36j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1311859,1382400,by decide,by decide⟩ : ℚ) (⟨3109801,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_72j10 n13062_7_73j10
private theorem n13062_9_296j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3109801,3276800,by decide,by decide⟩ : ℚ) (⟨8598049243,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_296v (by simp) n13062_9_296t10
private theorem n13062_9_297j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8598049243,9059696640,by decide,by decide⟩ : ℚ) (⟨5373825299,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_297v (by simp) n13062_9_297t10
private theorem n13062_8_148j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3109801,3276800,by decide,by decide⟩ : ℚ) (⟨5373825299,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_296j10 n13062_9_297j10
private theorem n13062_9_298j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5373825299,5662310400,by decide,by decide⟩ : ℚ) (⟨1592257687,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_298v (by simp) n13062_9_298t10
private theorem n13062_9_299j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592257687,1677721600,by decide,by decide⟩ : ℚ) (⟨134347849,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_299v (by simp) n13062_9_299t10
private theorem n13062_8_149j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5373825299,5662310400,by decide,by decide⟩ : ℚ) (⟨134347849,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_298j10 n13062_9_299j10
private theorem n13062_7_74j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3109801,3276800,by decide,by decide⟩ : ℚ) (⟨134347849,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_148j10 n13062_8_149j10
private theorem n13062_9_300j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134347849,141557760,by decide,by decide⟩ : ℚ) (⟨42991664779,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_300v (by simp) n13062_9_300t10
private theorem n13062_9_301j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42991664779,45298483200,by decide,by decide⟩ : ℚ) (⟨39807423,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_301v (by simp) n13062_9_301t10
private theorem n13062_8_150j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134347849,141557760,by decide,by decide⟩ : ℚ) (⟨39807423,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_300j10 n13062_9_301j10
private theorem n13062_9_302j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39807423,41943040,by decide,by decide⟩ : ℚ) (⟨42992367857,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_302v (by simp) n13062_9_302t10
private theorem n13062_9_303j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42992367857,45298483200,by decide,by decide⟩ : ℚ) (⟨10496269,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_303v (by simp) n13062_9_303t10
private theorem n13062_8_151j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39807423,41943040,by decide,by decide⟩ : ℚ) (⟨10496269,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_302j10 n13062_9_303j10
private theorem n13062_7_75j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134347849,141557760,by decide,by decide⟩ : ℚ) (⟨10496269,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_150j10 n13062_8_151j10
private theorem n13062_6_37j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3109801,3276800,by decide,by decide⟩ : ℚ) (⟨10496269,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_74j10 n13062_7_75j10
private theorem n13062_5_18j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1311859,1382400,by decide,by decide⟩ : ℚ) (⟨10496269,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_36j10 n13062_6_37j10
private theorem n13062_9_304j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10496269,11059200,by decide,by decide⟩ : ℚ) (⟨318467161,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_304v (by simp) n13062_9_304t10
private theorem n13062_9_305j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318467161,335544320,by decide,by decide⟩ : ℚ) (⟨5374176823,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_305v (by simp) n13062_9_305t10
private theorem n13062_8_152j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10496269,11059200,by decide,by decide⟩ : ℚ) (⟨5374176823,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_304j10 n13062_9_305j10
private theorem n13062_9_306j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5374176823,5662310400,by decide,by decide⟩ : ℚ) (⟨8598752273,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_306v (by simp) n13062_9_306t10
private theorem n13062_9_307j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8598752273,9059696640,by decide,by decide⟩ : ℚ) (⟨24880849,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_307v (by simp) n13062_9_307t10
private theorem n13062_8_153j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5374176823,5662310400,by decide,by decide⟩ : ℚ) (⟨24880849,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_306j10 n13062_9_307j10
private theorem n13062_7_76j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10496269,11059200,by decide,by decide⟩ : ℚ) (⟨24880849,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_152j10 n13062_8_153j10
private theorem n13062_9_308j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24880849,26214400,by decide,by decide⟩ : ℚ) (⟨42994451699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_308v (by simp) n13062_9_308t10
private theorem n13062_9_309j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42994451699,45298483200,by decide,by decide⟩ : ℚ) (⟨1074869881,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_309v (by simp) n13062_9_309t10
private theorem n13062_8_154j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24880849,26214400,by decide,by decide⟩ : ℚ) (⟨1074869881,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_308j10 n13062_9_309j10
private theorem n13062_9_310j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074869881,1132462080,by decide,by decide⟩ : ℚ) (⟨1592412507,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_310v (by simp) n13062_9_310t10
private theorem n13062_9_311j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592412507,1677721600,by decide,by decide⟩ : ℚ) (⟨16795109,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_311v (by simp) n13062_9_311t10
private theorem n13062_8_155j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074869881,1132462080,by decide,by decide⟩ : ℚ) (⟨16795109,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_310j10 n13062_9_311j10
private theorem n13062_7_77j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24880849,26214400,by decide,by decide⟩ : ℚ) (⟨16795109,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_154j10 n13062_8_155j10
private theorem n13062_6_38j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10496269,11059200,by decide,by decide⟩ : ℚ) (⟨16795109,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_76j10 n13062_7_77j10
private theorem n13062_9_312j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16795109,17694720,by decide,by decide⟩ : ℚ) (⟨42995819287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_312v (by simp) n13062_9_312t10
private theorem n13062_9_313j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42995819287,45298483200,by decide,by decide⟩ : ℚ) (⟨199056289,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_313v (by simp) n13062_9_313t10
private theorem n13062_8_156j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16795109,17694720,by decide,by decide⟩ : ℚ) (⟨199056289,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_312j10 n13062_9_313j10
private theorem n13062_9_314j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199056289,209715200,by decide,by decide⟩ : ℚ) (⟨8599299289,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_314v (by simp) n13062_9_314t10
private theorem n13062_9_315j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8599299289,9059696640,by decide,by decide⟩ : ℚ) (⟨671825521,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_315v (by simp) n13062_9_315t10
private theorem n13062_8_157j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199056289,209715200,by decide,by decide⟩ : ℚ) (⟨671825521,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_314j10 n13062_9_315j10
private theorem n13062_7_78j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16795109,17694720,by decide,by decide⟩ : ℚ) (⟨671825521,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_156j10 n13062_8_157j10
private theorem n13062_9_316j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671825521,707788800,by decide,by decide⟩ : ℚ) (⟨318497549,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_316v (by simp) n13062_9_316t10
private theorem n13062_9_317j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318497549,335544320,by decide,by decide⟩ : ℚ) (⟨5374687969,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_317v (by simp) n13062_9_317t10
private theorem n13062_8_158j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671825521,707788800,by decide,by decide⟩ : ℚ) (⟨5374687969,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_316j10 n13062_9_317j10
private theorem n13062_9_318j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5374687969,5662310400,by decide,by decide⟩ : ℚ) (⟨42997837249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_318v (by simp) n13062_9_318t10
private theorem n13062_9_319j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42997837249,45298483200,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_319v (by simp) n13062_9_319t10
private theorem n13062_8_159j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5374687969,5662310400,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_318j10 n13062_9_319j10
private theorem n13062_7_79j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671825521,707788800,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_158j10 n13062_8_159j10
private theorem n13062_6_39j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16795109,17694720,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_78j10 n13062_7_79j10
private theorem n13062_5_19j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10496269,11059200,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_38j10 n13062_6_39j10
private theorem n13062_4_9j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1311859,1382400,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_18j10 n13062_5_19j10
private theorem n13062_3_4j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨243,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_8j10 n13062_4_9j10
private theorem n13062_9_320j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨42998500799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_320v (by simp) n13062_9_320t10
private theorem n13062_9_321j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨42998500799,45298483200,by decide,by decide⟩ : ℚ) (⟨1074970771,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_321v (by simp) n13062_9_321t10
private theorem n13062_8_160j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨1074970771,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_320j10 n13062_9_321j10
private theorem n13062_9_322j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074970771,1132462080,by decide,by decide⟩ : ℚ) (⟨1592561471,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_322v (by simp) n13062_9_322t10
private theorem n13062_9_323j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592561471,1677721600,by decide,by decide⟩ : ℚ) (⟨671866991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_323v (by simp) n13062_9_323t10
private theorem n13062_8_161j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1074970771,1132462080,by decide,by decide⟩ : ℚ) (⟨671866991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_322j10 n13062_9_323j10
private theorem n13062_7_80j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨671866991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_160j10 n13062_8_161j10
private theorem n13062_9_324j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671866991,707788800,by decide,by decide⟩ : ℚ) (⟨8599962791,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_324v (by simp) n13062_9_324t10
private theorem n13062_9_325j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8599962791,9059696640,by decide,by decide⟩ : ℚ) (⟨199074719,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_325v (by simp) n13062_9_325t10
private theorem n13062_8_162j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671866991,707788800,by decide,by decide⟩ : ℚ) (⟨199074719,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_324j10 n13062_9_325j10
private theorem n13062_9_326j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199074719,209715200,by decide,by decide⟩ : ℚ) (⟨8600092693,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_326v (by simp) n13062_9_326t10
private theorem n13062_9_327j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8600092693,9059696640,by decide,by decide⟩ : ℚ) (⟨83985911,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_327v (by simp) n13062_9_327t10
private theorem n13062_8_163j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199074719,209715200,by decide,by decide⟩ : ℚ) (⟨83985911,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_326j10 n13062_9_327j10
private theorem n13062_7_81j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671866991,707788800,by decide,by decide⟩ : ℚ) (⟨83985911,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_162j10 n13062_8_163j10
private theorem n13062_6_40j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨83985911,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_80j10 n13062_7_81j10
private theorem n13062_9_328j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83985911,88473600,by decide,by decide⟩ : ℚ) (⟨1592633637,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_328v (by simp) n13062_9_328t10
private theorem n13062_9_329j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592633637,1677721600,by decide,by decide⟩ : ℚ) (⟨1075035719,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_329v (by simp) n13062_9_329t10
private theorem n13062_8_164j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83985911,88473600,by decide,by decide⟩ : ℚ) (⟨1075035719,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_328j10 n13062_9_329j10
private theorem n13062_9_330j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1075035719,1132462080,by decide,by decide⟩ : ℚ) (⟨43001748109,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_330v (by simp) n13062_9_330t10
private theorem n13062_9_331j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨43001748109,45298483200,by decide,by decide⟩ : ℚ) (⟨4977091,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_331v (by simp) n13062_9_331t10
private theorem n13062_8_165j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1075035719,1132462080,by decide,by decide⟩ : ℚ) (⟨4977091,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_330j10 n13062_9_331j10
private theorem n13062_7_82j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83985911,88473600,by decide,by decide⟩ : ℚ) (⟨4977091,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_164j10 n13062_8_165j10
private theorem n13062_9_332j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4977091,5242880,by decide,by decide⟩ : ℚ) (⟨43002383147,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_332v (by simp) n13062_9_332t10
private theorem n13062_9_333j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨43002383147,45298483200,by decide,by decide⟩ : ℚ) (⟨5375337353,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_333v (by simp) n13062_9_333t10
private theorem n13062_8_166j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4977091,5242880,by decide,by decide⟩ : ℚ) (⟨5375337353,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_332j10 n13062_9_333j10
private theorem n13062_9_334j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5375337353,5662310400,by decide,by decide⟩ : ℚ) (⟨318540839,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_334v (by simp) n13062_9_334t10
private theorem n13062_9_335j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318540839,335544320,by decide,by decide⟩ : ℚ) (⟨10498859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_335v (by simp) n13062_9_335t10
private theorem n13062_8_167j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5375337353,5662310400,by decide,by decide⟩ : ℚ) (⟨10498859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_334j10 n13062_9_335j10
private theorem n13062_7_83j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4977091,5242880,by decide,by decide⟩ : ℚ) (⟨10498859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_166j10 n13062_8_167j10
private theorem n13062_6_41j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨83985911,88473600,by decide,by decide⟩ : ℚ) (⟨10498859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_82j10 n13062_7_83j10
private theorem n13062_5_20j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨10498859,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_40j10 n13062_6_41j10
private theorem n13062_9_336j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10498859,11059200,by decide,by decide⟩ : ℚ) (⟨8600727683,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_336v (by simp) n13062_9_336t10
private theorem n13062_9_337j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨8600727683,9059696640,by decide,by decide⟩ : ℚ) (⟨199092357,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_337v (by simp) n13062_9_337t10
private theorem n13062_8_168j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10498859,11059200,by decide,by decide⟩ : ℚ) (⟨199092357,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_336j10 n13062_9_337j10
private theorem n13062_9_338j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199092357,209715200,by decide,by decide⟩ : ℚ) (⟨43004258549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_338v (by simp) n13062_9_338t10
private theorem n13062_9_339j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨43004258549,45298483200,by decide,by decide⟩ : ℚ) (⟨134389271,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_339v (by simp) n13062_9_339t10
private theorem n13062_8_169j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199092357,209715200,by decide,by decide⟩ : ℚ) (⟨134389271,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_338j10 n13062_9_339j10
private theorem n13062_7_84j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10498859,11059200,by decide,by decide⟩ : ℚ) (⟨134389271,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_168j10 n13062_8_169j10
private theorem n13062_9_340j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134389271,141557760,by decide,by decide⟩ : ℚ) (⟨1592773097,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_340v (by simp) n13062_9_340t10
private theorem n13062_9_341j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592773097,1677721600,by decide,by decide⟩ : ℚ) (⟨1075129481,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_341v (by simp) n13062_9_341t10
private theorem n13062_8_170j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134389271,141557760,by decide,by decide⟩ : ℚ) (⟨1075129481,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_340j10 n13062_9_341j10
private theorem n13062_9_342j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1075129481,1132462080,by decide,by decide⟩ : ℚ) (⟨43005483577,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_342v (by simp) n13062_9_342t10
private theorem n13062_9_343j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨43005483577,45298483200,by decide,by decide⟩ : ℚ) (⟨3110951,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_343v (by simp) n13062_9_343t10
private theorem n13062_8_171j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1075129481,1132462080,by decide,by decide⟩ : ℚ) (⟨3110951,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_342j10 n13062_9_343j10
private theorem n13062_7_85j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134389271,141557760,by decide,by decide⟩ : ℚ) (⟨3110951,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_170j10 n13062_8_171j10
private theorem n13062_6_42j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10498859,11059200,by decide,by decide⟩ : ℚ) (⟨3110951,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_84j10 n13062_7_85j10
private theorem n13062_9_344j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3110951,3276800,by decide,by decide⟩ : ℚ) (⟨1720243535,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_344v (by simp) n13062_9_344t10
private theorem n13062_9_345j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1720243535,1811939328,by decide,by decide⟩ : ℚ) (⟨5375798603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_345v (by simp) n13062_9_345t10
private theorem n13062_8_172j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3110951,3276800,by decide,by decide⟩ : ℚ) (⟨5375798603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_344j10 n13062_9_345j10
private theorem n13062_9_346j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5375798603,5662310400,by decide,by decide⟩ : ℚ) (⟨318568059,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_346v (by simp) n13062_9_346t10
private theorem n13062_9_347j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨318568059,335544320,by decide,by decide⟩ : ℚ) (⟨671984153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_347v (by simp) n13062_9_347t10
private theorem n13062_8_173j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5375798603,5662310400,by decide,by decide⟩ : ℚ) (⟨671984153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_346j10 n13062_9_347j10
private theorem n13062_7_86j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3110951,3276800,by decide,by decide⟩ : ℚ) (⟨671984153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_172j10 n13062_8_173j10
private theorem n13062_9_348j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671984153,707788800,by decide,by decide⟩ : ℚ) (⟨43007282299,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_348v (by simp) n13062_9_348t10
private theorem n13062_9_349j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨43007282299,45298483200,by decide,by decide⟩ : ℚ) (⟨39821831,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_349v (by simp) n13062_9_349t10
private theorem n13062_8_174j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671984153,707788800,by decide,by decide⟩ : ℚ) (⟨39821831,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_348j10 n13062_9_349j10
private theorem n13062_9_350j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39821831,41943040,by decide,by decide⟩ : ℚ) (⟨43007871329,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_350v (by simp) n13062_9_350t10
private theorem n13062_9_351j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨43007871329,45298483200,by decide,by decide⟩ : ℚ) (⟨262501,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_351v (by simp) n13062_9_351t10
private theorem n13062_8_175j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39821831,41943040,by decide,by decide⟩ : ℚ) (⟨262501,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_350j10 n13062_9_351j10
private theorem n13062_7_87j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨671984153,707788800,by decide,by decide⟩ : ℚ) (⟨262501,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_174j10 n13062_8_175j10
private theorem n13062_6_43j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨3110951,3276800,by decide,by decide⟩ : ℚ) (⟨262501,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_86j10 n13062_7_87j10
private theorem n13062_5_21j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨10498859,11059200,by decide,by decide⟩ : ℚ) (⟨262501,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_42j10 n13062_6_43j10
private theorem n13062_4_10j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨262501,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_20j10 n13062_5_21j10
private theorem n13062_9_352j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262501,276480,by decide,by decide⟩ : ℚ) (⟨1592905741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_352v (by simp) n13062_9_352t10
private theorem n13062_9_353j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1592905741,1677721600,by decide,by decide⟩ : ℚ) (⟨5376093103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_9_353v (by simp) n13062_9_353t10
private theorem n13062_8_176j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262501,276480,by decide,by decide⟩ : ℚ) (⟨5376093103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_9_352j10 n13062_9_353j10
private theorem n13062_8_177j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5376093103,5662310400,by decide,by decide⟩ : ℚ) (⟨24889653,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_177v (by simp) n13062_8_177t10
private theorem n13062_7_88j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262501,276480,by decide,by decide⟩ : ℚ) (⟨24889653,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_176j10 n13062_8_177j10
private theorem n13062_8_178j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24889653,26214400,by decide,by decide⟩ : ℚ) (⟨5376236309,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_178v (by simp) n13062_8_178t10
private theorem n13062_8_179j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5376236309,5662310400,by decide,by decide⟩ : ℚ) (⟨16800959,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_179v (by simp) n13062_8_179t10
private theorem n13062_7_89j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24889653,26214400,by decide,by decide⟩ : ℚ) (⟨16800959,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_178j10 n13062_8_179j10
private theorem n13062_6_44j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262501,276480,by decide,by decide⟩ : ℚ) (⟨16800959,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_88j10 n13062_7_89j10
private theorem n13062_8_180j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16800959,17694720,by decide,by decide⟩ : ℚ) (⟨39825013,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_180v (by simp) n13062_8_180t10
private theorem n13062_8_181j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨39825013,41943040,by decide,by decide⟩ : ℚ) (⟨672055741,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_181v (by simp) n13062_8_181t10
private theorem n13062_7_90j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16800959,17694720,by decide,by decide⟩ : ℚ) (⟨672055741,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_180j10 n13062_8_181j10
private theorem n13062_8_182j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672055741,707788800,by decide,by decide⟩ : ℚ) (⟨5376514393,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_182v (by simp) n13062_8_182t10
private theorem n13062_8_183j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5376514393,5662310400,by decide,by decide⟩ : ℚ) (⟨388931,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_183v (by simp) n13062_8_183t10
private theorem n13062_7_91j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672055741,707788800,by decide,by decide⟩ : ℚ) (⟨388931,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_182j10 n13062_8_183j10
private theorem n13062_6_45j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16800959,17694720,by decide,by decide⟩ : ℚ) (⟨388931,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_90j10 n13062_7_91j10
private theorem n13062_5_22j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262501,276480,by decide,by decide⟩ : ℚ) (⟨388931,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_44j10 n13062_6_45j10
private theorem n13062_8_184j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388931,409600,by decide,by decide⟩ : ℚ) (⟨215065967,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_184v (by simp) n13062_8_184t10
private theorem n13062_8_185j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨215065967,226492416,by decide,by decide⟩ : ℚ) (⟨134417887,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_185v (by simp) n13062_8_185t10
private theorem n13062_7_92j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388931,409600,by decide,by decide⟩ : ℚ) (⟨134417887,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_184j10 n13062_8_185j10
private theorem n13062_8_186j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134417887,141557760,by decide,by decide⟩ : ℚ) (⟨199140039,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_186v (by simp) n13062_8_186t10
private theorem n13062_8_187j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199140039,209715200,by decide,by decide⟩ : ℚ) (⟨84013217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_187v (by simp) n13062_8_187t10
private theorem n13062_7_93j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134417887,141557760,by decide,by decide⟩ : ℚ) (⟨84013217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_186j10 n13062_8_187j10
private theorem n13062_6_46j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388931,409600,by decide,by decide⟩ : ℚ) (⟨84013217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_92j10 n13062_7_93j10
private theorem n13062_8_188j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84013217,88473600,by decide,by decide⟩ : ℚ) (⟨5376909979,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_188v (by simp) n13062_8_188t10
private theorem n13062_8_189j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5376909979,5662310400,by decide,by decide⟩ : ℚ) (⟨4978679,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_189v (by simp) n13062_8_189t10
private theorem n13062_7_94j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84013217,88473600,by decide,by decide⟩ : ℚ) (⟨4978679,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_188j10 n13062_8_189j10
private theorem n13062_8_190j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4978679,5242880,by decide,by decide⟩ : ℚ) (⟨1075407181,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_190v (by simp) n13062_8_190t10
private theorem n13062_8_191j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1075407181,1132462080,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_191v (by simp) n13062_8_191t10
private theorem n13062_7_95j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨4978679,5242880,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_190j10 n13062_8_191j10
private theorem n13062_6_47j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84013217,88473600,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_94j10 n13062_7_95j10
private theorem n13062_5_23j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨388931,409600,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_46j10 n13062_6_47j10
private theorem n13062_4_11j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262501,276480,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_22j10 n13062_5_23j10
private theorem n13062_3_5j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨243,256,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_10j10 n13062_4_11j10
private theorem n13062_2_2j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨641,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_3_4j10 n13062_3_5j10
private theorem n13062_8_192j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨199154029,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_192v (by simp) n13062_8_192t10
private theorem n13062_8_193j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199154029,209715200,by decide,by decide⟩ : ℚ) (⟨672152383,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_193v (by simp) n13062_8_193t10
private theorem n13062_7_96j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨672152383,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_192j10 n13062_8_193j10
private theorem n13062_8_194j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672152383,707788800,by decide,by decide⟩ : ℚ) (⟨1075455713,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_194v (by simp) n13062_8_194t10
private theorem n13062_8_195j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨1075455713,1132462080,by decide,by decide⟩ : ℚ) (⟨622377,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_195v (by simp) n13062_8_195t10
private theorem n13062_7_97j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672152383,707788800,by decide,by decide⟩ : ℚ) (⟨622377,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_194j10 n13062_8_195j10
private theorem n13062_6_48j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨622377,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_96j10 n13062_7_97j10
private theorem n13062_8_196j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨622377,655360,by decide,by decide⟩ : ℚ) (⟨5377395203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_196v (by simp) n13062_8_196t10
private theorem n13062_8_197j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5377395203,5662310400,by decide,by decide⟩ : ℚ) (⟨672181541,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_197v (by simp) n13062_8_197t10
private theorem n13062_7_98j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨622377,655360,by decide,by decide⟩ : ℚ) (⟨672181541,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_196j10 n13062_8_197j10
private theorem n13062_8_198j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672181541,707788800,by decide,by decide⟩ : ℚ) (⟨199166987,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_198v (by simp) n13062_8_198t10
private theorem n13062_8_199j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨199166987,209715200,by decide,by decide⟩ : ℚ) (⟨2100611,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_8_199v (by simp) n13062_8_199t10
private theorem n13062_7_99j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672181541,707788800,by decide,by decide⟩ : ℚ) (⟨2100611,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_8_198j10 n13062_8_199j10
private theorem n13062_6_49j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨622377,655360,by decide,by decide⟩ : ℚ) (⟨2100611,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_98j10 n13062_7_99j10
private theorem n13062_5_24j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨2100611,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_48j10 n13062_6_49j10
private theorem n13062_7_100j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2100611,2211840,by decide,by decide⟩ : ℚ) (⟨24896633,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_100v (by simp) n13062_7_100t10
private theorem n13062_7_101j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24896633,26214400,by decide,by decide⟩ : ℚ) (⟨84027781,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_101v (by simp) n13062_7_101t10
private theorem n13062_6_50j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2100611,2211840,by decide,by decide⟩ : ℚ) (⟨84027781,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_100j10 n13062_7_101j10
private theorem n13062_7_102j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84027781,88473600,by decide,by decide⟩ : ℚ) (⟨134446997,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_102v (by simp) n13062_7_102t10
private theorem n13062_7_103j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨134446997,141557760,by decide,by decide⟩ : ℚ) (⟨48629,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_103v (by simp) n13062_7_103t10
private theorem n13062_6_51j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84027781,88473600,by decide,by decide⟩ : ℚ) (⟨48629,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_102j10 n13062_7_103j10
private theorem n13062_5_25j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2100611,2211840,by decide,by decide⟩ : ℚ) (⟨48629,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_50j10 n13062_6_51j10
private theorem n13062_4_12j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨48629,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_24j10 n13062_5_25j10
private theorem n13062_7_104j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48629,51200,by decide,by decide⟩ : ℚ) (⟨26890367,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_104v (by simp) n13062_7_104t10
private theorem n13062_7_105j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨26890367,28311552,by decide,by decide⟩ : ℚ) (⟨84033827,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_105v (by simp) n13062_7_105t10
private theorem n13062_6_52j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48629,51200,by decide,by decide⟩ : ℚ) (⟨84033827,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_104j10 n13062_7_105j10
private theorem n13062_7_106j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84033827,88473600,by decide,by decide⟩ : ℚ) (⟨24899319,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_106v (by simp) n13062_7_106t10
private theorem n13062_7_107j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨24899319,26214400,by decide,by decide⟩ : ℚ) (⟨2100913,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_107v (by simp) n13062_7_107t10
private theorem n13062_6_53j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84033827,88473600,by decide,by decide⟩ : ℚ) (⟨2100913,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_106j10 n13062_7_107j10
private theorem n13062_5_26j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48629,51200,by decide,by decide⟩ : ℚ) (⟨2100913,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_52j10 n13062_6_53j10
private theorem n13062_7_108j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2100913,2211840,by decide,by decide⟩ : ℚ) (⟨672302251,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_108v (by simp) n13062_7_108t10
private theorem n13062_7_109j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672302251,707788800,by decide,by decide⟩ : ℚ) (⟨622511,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_109v (by simp) n13062_7_109t10
private theorem n13062_6_54j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2100913,2211840,by decide,by decide⟩ : ℚ) (⟨622511,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_108j10 n13062_7_109j10
private theorem n13062_7_110j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨622511,655360,by decide,by decide⟩ : ℚ) (⟨672321041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_110v (by simp) n13062_7_110t10
private theorem n13062_7_111j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨672321041,707788800,by decide,by decide⟩ : ℚ) (⟨164143,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_7_111v (by simp) n13062_7_111t10
private theorem n13062_6_55j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨622511,655360,by decide,by decide⟩ : ℚ) (⟨164143,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_7_110j10 n13062_7_111j10
private theorem n13062_5_27j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨2100913,2211840,by decide,by decide⟩ : ℚ) (⟨164143,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_54j10 n13062_6_55j10
private theorem n13062_4_13j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨48629,51200,by decide,by decide⟩ : ℚ) (⟨164143,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_26j10 n13062_5_27j10
private theorem n13062_3_6j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨164143,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_12j10 n13062_4_13j10
private theorem n13062_6_56j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨164143,172800,by decide,by decide⟩ : ℚ) (⟨84043207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_56v (by simp) n13062_6_56t10
private theorem n13062_6_57j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨84043207,88473600,by decide,by decide⟩ : ℚ) (⟨389097,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_57v (by simp) n13062_6_57t10
private theorem n13062_5_28j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨164143,172800,by decide,by decide⟩ : ℚ) (⟨389097,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_56j10 n13062_6_57j10
private theorem n13062_6_58j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨389097,409600,by decide,by decide⟩ : ℚ) (⟨16809289,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_58v (by simp) n13062_6_58t10
private theorem n13062_6_59j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨16809289,17694720,by decide,by decide⟩ : ℚ) (⟨262649,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_6_59v (by simp) n13062_6_59t10
private theorem n13062_5_29j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨389097,409600,by decide,by decide⟩ : ℚ) (⟨262649,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_6_58j10 n13062_6_59j10
private theorem n13062_4_14j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨164143,172800,by decide,by decide⟩ : ℚ) (⟨262649,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_5_28j10 n13062_5_29j10
private theorem n13062_4_15j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨262649,276480,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13062_4_15v (by simp) n13062_4_15t10
private theorem n13062_3_7j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨164143,172800,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_4_14j10 n13062_4_15j10
private theorem n13062_2_3j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨641,675,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_3_6j10 n13062_3_7j10
private theorem n13062_1_1j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨5123,5400,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_2_2j10 n13062_2_3j10
private theorem n13062_0_0j10 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13062_1_0j10 n13062_1_1j10
private theorem n13062_0_0j4 : SpanFeatureComponent (atomOwner ⟨13062,by decide⟩) 189 (⟨511,540,by decide,by decide⟩ : ℚ) (⟨19,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion204.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13062_valid endpointValue13063_valid endpointPass13062_4
theorem atomReplay13062 : Numerics.SpanFeatureBounds (atomOwner ⟨13062,by decide⟩) (atomSpan ⟨13062,by decide⟩) (atomLeft ⟨13062,by decide⟩) (atomRight ⟨13062,by decide⟩) := by
  have hs : atomSpan ⟨13062,by decide⟩ = 189 := by decide +kernel
  have hl : atomLeft ⟨13062,by decide⟩ = (⟨511,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13062,by decide⟩ = (⟨19,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13062_0_0j0
  · exact n13062_0_0j1
  · exact n13062_0_0j2
  · exact n13062_0_0j3
  · exact n13062_0_0j4
  · exact n13062_0_0j5
  · exact n13062_0_0j6
  · exact n13062_0_0j7
  · exact n13062_0_0j8
  · exact n13062_0_0j9
  · exact n13062_0_0j10
private theorem n13063_0_0j0 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t0
private theorem n13063_0_0j1 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t1
private theorem n13063_0_0j2 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t2
private theorem n13063_0_0j3 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t3
private theorem n13063_0_0j6 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes190) n13063_0_0v (fun _ => activeSpan190) n13063_0_0t6
private theorem n13063_0_0j7 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t7
private theorem n13063_0_0j8 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t8
private theorem n13063_0_0j9 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_0_0v (by simp) n13063_0_0t9
private theorem n13063_1_0j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨5137,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_1_0v (by simp) n13063_1_0t5
private theorem n13063_2_2j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨5137,5400,by decide,by decide⟩ : ℚ) (⟨381,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_2_2v (by simp) n13063_2_2t5
private theorem n13063_3_6j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨381,400,by decide,by decide⟩ : ℚ) (⟨164699,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_3_6v (by simp) n13063_3_6t5
private theorem n13063_4_14j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨164699,172800,by decide,by decide⟩ : ℚ) (⟨9763,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_4_14v (by simp) n13063_4_14t5
private theorem n13063_4_15j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨9763,10240,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13063_4_15v (by simp) n13063_4_15t5
private theorem n13063_3_7j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨164699,172800,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13063_4_14j5 n13063_4_15j5
private theorem n13063_2_3j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨381,400,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13063_3_6j5 n13063_3_7j5
private theorem n13063_1_1j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨5137,5400,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13063_2_2j5 n13063_2_3j5
private theorem n13063_0_0j5 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13063_1_0j5 n13063_1_1j5
private theorem n13063_0_0j4 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion205.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13063_valid endpointValue13064_valid endpointPass13063_4
private theorem n13063_0_0j10 : SpanFeatureComponent (atomOwner ⟨13063,by decide⟩) 190 (⟨19,20,by decide,by decide⟩ : ℚ) (⟨103,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion358.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13063_valid endpointValue13064_valid endpointPass13063_10
theorem atomReplay13063 : Numerics.SpanFeatureBounds (atomOwner ⟨13063,by decide⟩) (atomSpan ⟨13063,by decide⟩) (atomLeft ⟨13063,by decide⟩) (atomRight ⟨13063,by decide⟩) := by
  have hs : atomSpan ⟨13063,by decide⟩ = 190 := by decide +kernel
  have hl : atomLeft ⟨13063,by decide⟩ = (⟨19,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13063,by decide⟩ = (⟨103,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13063_0_0j0
  · exact n13063_0_0j1
  · exact n13063_0_0j2
  · exact n13063_0_0j3
  · exact n13063_0_0j4
  · exact n13063_0_0j5
  · exact n13063_0_0j6
  · exact n13063_0_0j7
  · exact n13063_0_0j8
  · exact n13063_0_0j9
  · exact n13063_0_0j10
private theorem n13064_0_0j0 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t0
private theorem n13064_0_0j1 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t1
private theorem n13064_0_0j2 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t2
private theorem n13064_0_0j3 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t3
private theorem n13064_0_0j5 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t5
private theorem n13064_0_0j6 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes190) n13064_0_0v (fun _ => activeSpan190) n13064_0_0t6
private theorem n13064_0_0j7 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t7
private theorem n13064_0_0j8 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t8
private theorem n13064_0_0j9 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13064_0_0v (by simp) n13064_0_0t9
private theorem n13064_0_0j4 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion205.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13064_valid endpointValue13065_valid endpointPass13064_4
private theorem n13064_0_0j10 : SpanFeatureComponent (atomOwner ⟨13064,by decide⟩) 190 (⟨103,108,by decide,by decide⟩ : ℚ) (⟨191,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion358.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13064_valid endpointValue13065_valid endpointPass13064_10
theorem atomReplay13064 : Numerics.SpanFeatureBounds (atomOwner ⟨13064,by decide⟩) (atomSpan ⟨13064,by decide⟩) (atomLeft ⟨13064,by decide⟩) (atomRight ⟨13064,by decide⟩) := by
  have hs : atomSpan ⟨13064,by decide⟩ = 190 := by decide +kernel
  have hl : atomLeft ⟨13064,by decide⟩ = (⟨103,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13064,by decide⟩ = (⟨191,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13064_0_0j0
  · exact n13064_0_0j1
  · exact n13064_0_0j2
  · exact n13064_0_0j3
  · exact n13064_0_0j4
  · exact n13064_0_0j5
  · exact n13064_0_0j6
  · exact n13064_0_0j7
  · exact n13064_0_0j8
  · exact n13064_0_0j9
  · exact n13064_0_0j10
private theorem n13065_0_0j0 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t0
private theorem n13065_0_0j1 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t1
private theorem n13065_0_0j2 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t2
private theorem n13065_0_0j3 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t3
private theorem n13065_0_0j6 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes191) n13065_0_0v (fun _ => activeSpan191) n13065_0_0t6
private theorem n13065_0_0j7 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t7
private theorem n13065_0_0j8 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t8
private theorem n13065_0_0j9 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_0_0v (by simp) n13065_0_0t9
private theorem n13065_1_0j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨383,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_1_0v (by simp) n13065_1_0t5
private theorem n13065_2_2j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨383,400,by decide,by decide⟩ : ℚ) (⟨6139,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_2_2v (by simp) n13065_2_2t5
private theorem n13065_3_6j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨6139,6400,by decide,by decide⟩ : ℚ) (⟨49141,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_3_6v (by simp) n13065_3_6t5
private theorem n13065_3_7j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨49141,51200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13065_3_7v (by simp) n13065_3_7t5
private theorem n13065_2_3j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨6139,6400,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13065_3_6j5 n13065_3_7j5
private theorem n13065_1_1j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨383,400,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13065_2_2j5 n13065_2_3j5
private theorem n13065_0_0j5 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13065_1_0j5 n13065_1_1j5
private theorem n13065_0_0j4 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion206.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13065_valid endpointValue13066_valid endpointPass13065_4
private theorem n13065_0_0j10 : SpanFeatureComponent (atomOwner ⟨13065,by decide⟩) 191 (⟨191,200,by decide,by decide⟩ : ℚ) (⟨24,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion359.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13065_valid endpointValue13066_valid endpointPass13065_10
theorem atomReplay13065 : Numerics.SpanFeatureBounds (atomOwner ⟨13065,by decide⟩) (atomSpan ⟨13065,by decide⟩) (atomLeft ⟨13065,by decide⟩) (atomRight ⟨13065,by decide⟩) := by
  have hs : atomSpan ⟨13065,by decide⟩ = 191 := by decide +kernel
  have hl : atomLeft ⟨13065,by decide⟩ = (⟨191,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13065,by decide⟩ = (⟨24,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13065_0_0j0
  · exact n13065_0_0j1
  · exact n13065_0_0j2
  · exact n13065_0_0j3
  · exact n13065_0_0j4
  · exact n13065_0_0j5
  · exact n13065_0_0j6
  · exact n13065_0_0j7
  · exact n13065_0_0j8
  · exact n13065_0_0j9
  · exact n13065_0_0j10
private theorem n13066_0_0j0 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t0
private theorem n13066_0_0j1 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t1
private theorem n13066_0_0j2 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t2
private theorem n13066_0_0j3 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t3
private theorem n13066_0_0j5 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t5
private theorem n13066_0_0j6 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes192) n13066_0_0v (fun _ => activeSpan192) n13066_0_0t6
private theorem n13066_0_0j7 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t7
private theorem n13066_0_0j8 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t8
private theorem n13066_0_0j9 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13066_0_0v (by simp) n13066_0_0t9
private theorem n13066_0_0j4 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion207.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13066_valid endpointValue13067_valid endpointPass13066_4
private theorem n13066_0_0j10 : SpanFeatureComponent (atomOwner ⟨13066,by decide⟩) 192 (⟨24,25,by decide,by decide⟩ : ℚ) (⟨193,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion360.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13066_valid endpointValue13067_valid endpointPass13066_10
theorem atomReplay13066 : Numerics.SpanFeatureBounds (atomOwner ⟨13066,by decide⟩) (atomSpan ⟨13066,by decide⟩) (atomLeft ⟨13066,by decide⟩) (atomRight ⟨13066,by decide⟩) := by
  have hs : atomSpan ⟨13066,by decide⟩ = 192 := by decide +kernel
  have hl : atomLeft ⟨13066,by decide⟩ = (⟨24,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13066,by decide⟩ = (⟨193,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13066_0_0j0
  · exact n13066_0_0j1
  · exact n13066_0_0j2
  · exact n13066_0_0j3
  · exact n13066_0_0j4
  · exact n13066_0_0j5
  · exact n13066_0_0j6
  · exact n13066_0_0j7
  · exact n13066_0_0j8
  · exact n13066_0_0j9
  · exact n13066_0_0j10
private theorem n13067_0_0j0 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t0
private theorem n13067_0_0j1 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t1
private theorem n13067_0_0j2 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t2
private theorem n13067_0_0j3 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t3
private theorem n13067_0_0j6 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes193) n13067_0_0v (fun _ => activeSpan193) n13067_0_0t6
private theorem n13067_0_0j7 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t7
private theorem n13067_0_0j8 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t8
private theorem n13067_0_0j9 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_0_0v (by simp) n13067_0_0t9
private theorem n13067_1_0j5 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨5213,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_1_0v (by simp) n13067_1_0t5
private theorem n13067_2_2j5 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨5213,5400,by decide,by decide⟩ : ℚ) (⟨6181,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_2_2v (by simp) n13067_2_2t5
private theorem n13067_2_3j5 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨6181,6400,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13067_2_3v (by simp) n13067_2_3t5
private theorem n13067_1_1j5 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨5213,5400,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13067_2_2j5 n13067_2_3j5
private theorem n13067_0_0j5 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13067_1_0j5 n13067_1_1j5
private theorem n13067_0_0j4 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion208.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13067_valid endpointValue13068_valid endpointPass13067_4
private theorem n13067_0_0j10 : SpanFeatureComponent (atomOwner ⟨13067,by decide⟩) 193 (⟨193,200,by decide,by decide⟩ : ℚ) (⟨2609,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion361.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13067_valid endpointValue13068_valid endpointPass13067_10
theorem atomReplay13067 : Numerics.SpanFeatureBounds (atomOwner ⟨13067,by decide⟩) (atomSpan ⟨13067,by decide⟩) (atomLeft ⟨13067,by decide⟩) (atomRight ⟨13067,by decide⟩) := by
  have hs : atomSpan ⟨13067,by decide⟩ = 193 := by decide +kernel
  have hl : atomLeft ⟨13067,by decide⟩ = (⟨193,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13067,by decide⟩ = (⟨2609,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13067_0_0j0
  · exact n13067_0_0j1
  · exact n13067_0_0j2
  · exact n13067_0_0j3
  · exact n13067_0_0j4
  · exact n13067_0_0j5
  · exact n13067_0_0j6
  · exact n13067_0_0j7
  · exact n13067_0_0j8
  · exact n13067_0_0j9
  · exact n13067_0_0j10
private theorem n13068_0_0j0 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t0
private theorem n13068_0_0j1 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t1
private theorem n13068_0_0j2 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t2
private theorem n13068_0_0j3 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t3
private theorem n13068_0_0j6 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes193) n13068_0_0v (fun _ => activeSpan193) n13068_0_0t6
private theorem n13068_0_0j7 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t7
private theorem n13068_0_0j8 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t8
private theorem n13068_0_0j9 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_0_0v (by simp) n13068_0_0t9
private theorem n13068_1_0j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨5231,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_1_0v (by simp) n13068_1_0t5
private theorem n13068_2_2j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨5231,5400,by decide,by decide⟩ : ℚ) (⟨1309,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_2_2v (by simp) n13068_2_2t5
private theorem n13068_3_6j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨1309,1350,by decide,by decide⟩ : ℚ) (⟨167599,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_3_6v (by simp) n13068_3_6t5
private theorem n13068_3_7j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨167599,172800,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13068_3_7v (by simp) n13068_3_7t5
private theorem n13068_2_3j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨1309,1350,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13068_3_6j5 n13068_3_7j5
private theorem n13068_1_1j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨5231,5400,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13068_2_2j5 n13068_2_3j5
private theorem n13068_0_0j5 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13068_1_0j5 n13068_1_1j5
private theorem n13068_0_0j4 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion208.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13068_valid endpointValue13069_valid endpointPass13068_4
private theorem n13068_0_0j10 : SpanFeatureComponent (atomOwner ⟨13068,by decide⟩) 193 (⟨2609,2700,by decide,by decide⟩ : ℚ) (⟨97,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion361.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13068_valid endpointValue13069_valid endpointPass13068_10
theorem atomReplay13068 : Numerics.SpanFeatureBounds (atomOwner ⟨13068,by decide⟩) (atomSpan ⟨13068,by decide⟩) (atomLeft ⟨13068,by decide⟩) (atomRight ⟨13068,by decide⟩) := by
  have hs : atomSpan ⟨13068,by decide⟩ = 193 := by decide +kernel
  have hl : atomLeft ⟨13068,by decide⟩ = (⟨2609,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13068,by decide⟩ = (⟨97,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13068_0_0j0
  · exact n13068_0_0j1
  · exact n13068_0_0j2
  · exact n13068_0_0j3
  · exact n13068_0_0j4
  · exact n13068_0_0j5
  · exact n13068_0_0j6
  · exact n13068_0_0j7
  · exact n13068_0_0j8
  · exact n13068_0_0j9
  · exact n13068_0_0j10
private theorem n13069_0_0j0 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t0
private theorem n13069_0_0j1 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t1
private theorem n13069_0_0j2 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t2
private theorem n13069_0_0j3 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t3
private theorem n13069_0_0j6 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes194) n13069_0_0v (fun _ => activeSpan194) n13069_0_0t6
private theorem n13069_0_0j7 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t7
private theorem n13069_0_0j8 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t8
private theorem n13069_0_0j9 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_0_0v (by simp) n13069_0_0t9
private theorem n13069_1_0j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨1049,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_1_0v (by simp) n13069_1_0t5
private theorem n13069_2_2j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨1049,1080,by decide,by decide⟩ : ℚ) (⟨389,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_2_2v (by simp) n13069_2_2t5
private theorem n13069_3_6j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨389,400,by decide,by decide⟩ : ℚ) (⟨33631,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_3_6v (by simp) n13069_3_6t5
private theorem n13069_3_7j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨33631,34560,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13069_3_7v (by simp) n13069_3_7t5
private theorem n13069_2_3j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨389,400,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13069_3_6j5 n13069_3_7j5
private theorem n13069_1_1j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨1049,1080,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13069_2_2j5 n13069_2_3j5
private theorem n13069_0_0j5 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13069_1_0j5 n13069_1_1j5
private theorem n13069_0_0j4 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion209.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13069_valid endpointValue13070_valid endpointPass13069_4
private theorem n13069_0_0j10 : SpanFeatureComponent (atomOwner ⟨13069,by decide⟩) 194 (⟨97,100,by decide,by decide⟩ : ℚ) (⟨2629,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion362.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13069_valid endpointValue13070_valid endpointPass13069_10
theorem atomReplay13069 : Numerics.SpanFeatureBounds (atomOwner ⟨13069,by decide⟩) (atomSpan ⟨13069,by decide⟩) (atomLeft ⟨13069,by decide⟩) (atomRight ⟨13069,by decide⟩) := by
  have hs : atomSpan ⟨13069,by decide⟩ = 194 := by decide +kernel
  have hl : atomLeft ⟨13069,by decide⟩ = (⟨97,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13069,by decide⟩ = (⟨2629,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13069_0_0j0
  · exact n13069_0_0j1
  · exact n13069_0_0j2
  · exact n13069_0_0j3
  · exact n13069_0_0j4
  · exact n13069_0_0j5
  · exact n13069_0_0j6
  · exact n13069_0_0j7
  · exact n13069_0_0j8
  · exact n13069_0_0j9
  · exact n13069_0_0j10
private theorem n13070_0_0j0 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t0
private theorem n13070_0_0j1 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t1
private theorem n13070_0_0j2 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t2
private theorem n13070_0_0j3 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t3
private theorem n13070_0_0j5 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t5
private theorem n13070_0_0j6 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes194) n13070_0_0v (fun _ => activeSpan194) n13070_0_0t6
private theorem n13070_0_0j7 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t7
private theorem n13070_0_0j8 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t8
private theorem n13070_0_0j9 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13070_0_0v (by simp) n13070_0_0t9
private theorem n13070_0_0j4 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion209.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13070_valid endpointValue13071_valid endpointPass13070_4
private theorem n13070_0_0j10 : SpanFeatureComponent (atomOwner ⟨13070,by decide⟩) 194 (⟨2629,2700,by decide,by decide⟩ : ℚ) (⟨39,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion362.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13070_valid endpointValue13071_valid endpointPass13070_10
theorem atomReplay13070 : Numerics.SpanFeatureBounds (atomOwner ⟨13070,by decide⟩) (atomSpan ⟨13070,by decide⟩) (atomLeft ⟨13070,by decide⟩) (atomRight ⟨13070,by decide⟩) := by
  have hs : atomSpan ⟨13070,by decide⟩ = 194 := by decide +kernel
  have hl : atomLeft ⟨13070,by decide⟩ = (⟨2629,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13070,by decide⟩ = (⟨39,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13070_0_0j0
  · exact n13070_0_0j1
  · exact n13070_0_0j2
  · exact n13070_0_0j3
  · exact n13070_0_0j4
  · exact n13070_0_0j5
  · exact n13070_0_0j6
  · exact n13070_0_0j7
  · exact n13070_0_0j8
  · exact n13070_0_0j9
  · exact n13070_0_0j10
private theorem n13071_0_0j0 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t0
private theorem n13071_0_0j1 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t1
private theorem n13071_0_0j2 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t2
private theorem n13071_0_0j3 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t3
private theorem n13071_0_0j6 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes195) n13071_0_0v (fun _ => activeSpan195) n13071_0_0t6
private theorem n13071_0_0j7 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t7
private theorem n13071_0_0j8 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t8
private theorem n13071_0_0j9 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_0_0v (by simp) n13071_0_0t9
private theorem n13071_1_0j5 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨5267,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_1_0v (by simp) n13071_1_0t5
private theorem n13071_2_2j5 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨5267,5400,by decide,by decide⟩ : ℚ) (⟨1249,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_2_2v (by simp) n13071_2_2t5
private theorem n13071_2_3j5 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨1249,1280,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13071_2_3v (by simp) n13071_2_3t5
private theorem n13071_1_1j5 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨5267,5400,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13071_2_2j5 n13071_2_3j5
private theorem n13071_0_0j5 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13071_1_0j5 n13071_1_1j5
private theorem n13071_0_0j4 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion210.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13071_valid endpointValue13072_valid endpointPass13071_4
private theorem n13071_0_0j10 : SpanFeatureComponent (atomOwner ⟨13071,by decide⟩) 195 (⟨39,40,by decide,by decide⟩ : ℚ) (⟨659,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion363.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13071_valid endpointValue13072_valid endpointPass13071_10
theorem atomReplay13071 : Numerics.SpanFeatureBounds (atomOwner ⟨13071,by decide⟩) (atomSpan ⟨13071,by decide⟩) (atomLeft ⟨13071,by decide⟩) (atomRight ⟨13071,by decide⟩) := by
  have hs : atomSpan ⟨13071,by decide⟩ = 195 := by decide +kernel
  have hl : atomLeft ⟨13071,by decide⟩ = (⟨39,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13071,by decide⟩ = (⟨659,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13071_0_0j0
  · exact n13071_0_0j1
  · exact n13071_0_0j2
  · exact n13071_0_0j3
  · exact n13071_0_0j4
  · exact n13071_0_0j5
  · exact n13071_0_0j6
  · exact n13071_0_0j7
  · exact n13071_0_0j8
  · exact n13071_0_0j9
  · exact n13071_0_0j10
private theorem n13072_0_0j0 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t0
private theorem n13072_0_0j1 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t1
private theorem n13072_0_0j2 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t2
private theorem n13072_0_0j3 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t3
private theorem n13072_0_0j6 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes195) n13072_0_0v (fun _ => activeSpan195) n13072_0_0t6
private theorem n13072_0_0j7 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t7
private theorem n13072_0_0j8 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t8
private theorem n13072_0_0j9 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_0_0v (by simp) n13072_0_0t9
private theorem n13072_1_0j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_1_0v (by simp) n13072_1_0t5
private theorem n13072_7_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨138207251,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_0v (by simp) n13072_7_0t4
private theorem n13072_8_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138207251,141557760,by decide,by decide⟩ : ℚ) (⟨1105677857,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_2v (by simp) n13072_8_2t4
private theorem n13072_8_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1105677857,1132462080,by decide,by decide⟩ : ℚ) (⟨3199357,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_3v (by simp) n13072_8_3t4
private theorem n13072_7_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138207251,141557760,by decide,by decide⟩ : ℚ) (⟨3199357,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_2j4 n13072_8_3j4
private theorem n13072_6_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨3199357,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_0j4 n13072_7_1j4
private theorem n13072_8_4j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3199357,3276800,by decide,by decide⟩ : ℚ) (⟨5528588867,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_4v (by simp) n13072_8_4t4
private theorem n13072_8_5j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5528588867,5662310400,by decide,by decide⟩ : ℚ) (⟨691086149,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_5v (by simp) n13072_8_5t4
private theorem n13072_7_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3199357,3276800,by decide,by decide⟩ : ℚ) (⟨691086149,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_4j4 n13072_8_5j4
private theorem n13072_8_6j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691086149,707788800,by decide,by decide⟩ : ℚ) (⟨40953999,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_6v (by simp) n13072_8_6t4
private theorem n13072_8_7j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨40953999,41943040,by decide,by decide⟩ : ℚ) (⟨2159723,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_7v (by simp) n13072_8_7t4
private theorem n13072_7_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691086149,707788800,by decide,by decide⟩ : ℚ) (⟨2159723,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_6j4 n13072_8_7j4
private theorem n13072_6_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3199357,3276800,by decide,by decide⟩ : ℚ) (⟨2159723,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_2j4 n13072_7_3j4
private theorem n13072_5_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨2159723,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_0j4 n13072_6_1j4
private theorem n13072_8_8j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2159723,2211840,by decide,by decide⟩ : ℚ) (⟨5528992231,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_8v (by simp) n13072_8_8t4
private theorem n13072_8_9j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5528992231,5662310400,by decide,by decide⟩ : ℚ) (⟨25597657,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_9v (by simp) n13072_8_9t4
private theorem n13072_7_4j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2159723,2211840,by decide,by decide⟩ : ℚ) (⟨25597657,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_8j4 n13072_8_9j4
private theorem n13072_8_10j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25597657,26214400,by decide,by decide⟩ : ℚ) (⟨5529195917,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_10v (by simp) n13072_8_10t4
private theorem n13072_8_11j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5529195917,5662310400,by decide,by decide⟩ : ℚ) (⟨17279057,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_11v (by simp) n13072_8_11t4
private theorem n13072_7_5j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25597657,26214400,by decide,by decide⟩ : ℚ) (⟨17279057,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_10j4 n13072_8_11j4
private theorem n13072_6_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2159723,2211840,by decide,by decide⟩ : ℚ) (⟨17279057,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_4j4 n13072_7_5j4
private theorem n13072_8_12j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17279057,17694720,by decide,by decide⟩ : ℚ) (⟨8191705,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_12v (by simp) n13072_8_12t4
private theorem n13072_8_13j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8191705,8388608,by decide,by decide⟩ : ℚ) (⟨691187977,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_13v (by simp) n13072_8_13t4
private theorem n13072_7_6j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17279057,17694720,by decide,by decide⟩ : ℚ) (⟨691187977,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_12j4 n13072_8_13j4
private theorem n13072_8_14j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691187977,707788800,by decide,by decide⟩ : ℚ) (⟨5529607057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_14v (by simp) n13072_8_14t4
private theorem n13072_8_15j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5529607057,5662310400,by decide,by decide⟩ : ℚ) (⟨50001,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_15v (by simp) n13072_8_15t4
private theorem n13072_7_7j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691187977,707788800,by decide,by decide⟩ : ℚ) (⟨50001,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_14j4 n13072_8_15j4
private theorem n13072_6_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17279057,17694720,by decide,by decide⟩ : ℚ) (⟨50001,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_6j4 n13072_7_7j4
private theorem n13072_5_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2159723,2211840,by decide,by decide⟩ : ℚ) (⟨50001,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_2j4 n13072_6_3j4
private theorem n13072_4_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨50001,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_0j4 n13072_5_1j4
private theorem n13072_8_16j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨50001,51200,by decide,by decide⟩ : ℚ) (⟨1105962883,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_16v (by simp) n13072_8_16t4
private theorem n13072_8_17j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1105962883,1132462080,by decide,by decide⟩ : ℚ) (⟨138247963,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_17v (by simp) n13072_8_17t4
private theorem n13072_7_8j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨50001,51200,by decide,by decide⟩ : ℚ) (⟨138247963,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_16j4 n13072_8_17j4
private theorem n13072_8_18j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138247963,141557760,by decide,by decide⟩ : ℚ) (⟨204815663,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_18v (by simp) n13072_8_18t4
private theorem n13072_8_19j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204815663,209715200,by decide,by decide⟩ : ℚ) (⟨86408243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_19v (by simp) n13072_8_19t4
private theorem n13072_7_9j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138247963,141557760,by decide,by decide⟩ : ℚ) (⟨86408243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_18j4 n13072_8_19j4
private theorem n13072_6_4j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨50001,51200,by decide,by decide⟩ : ℚ) (⟨86408243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_8j4 n13072_7_9j4
private theorem n13072_8_20j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86408243,88473600,by decide,by decide⟩ : ℚ) (⟨5530232467,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_20v (by simp) n13072_8_20t4
private theorem n13072_8_21j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5530232467,5662310400,by decide,by decide⟩ : ℚ) (⟨5120683,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_21v (by simp) n13072_8_21t4
private theorem n13072_7_10j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86408243,88473600,by decide,by decide⟩ : ℚ) (⟨5120683,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_20j4 n13072_8_21j4
private theorem n13072_8_22j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5120683,5242880,by decide,by decide⟩ : ℚ) (⟨1106088613,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_22v (by simp) n13072_8_22t4
private theorem n13072_8_23j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106088613,1132462080,by decide,by decide⟩ : ℚ) (⟨10801853,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_23v (by simp) n13072_8_23t4
private theorem n13072_7_11j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5120683,5242880,by decide,by decide⟩ : ℚ) (⟨10801853,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_22j4 n13072_8_23j4
private theorem n13072_6_5j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86408243,88473600,by decide,by decide⟩ : ℚ) (⟨10801853,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_10j4 n13072_7_11j4
private theorem n13072_5_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨50001,51200,by decide,by decide⟩ : ℚ) (⟨10801853,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_4j4 n13072_6_5j4
private theorem n13072_8_24j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10801853,11059200,by decide,by decide⟩ : ℚ) (⟨204839061,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_24v (by simp) n13072_8_24t4
private theorem n13072_8_25j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204839061,209715200,by decide,by decide⟩ : ℚ) (⟨691345099,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_25v (by simp) n13072_8_25t4
private theorem n13072_7_12j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10801853,11059200,by decide,by decide⟩ : ℚ) (⟨691345099,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_24j4 n13072_8_25j4
private theorem n13072_8_26j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691345099,707788800,by decide,by decide⟩ : ℚ) (⟨1106173433,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_26v (by simp) n13072_8_26t4
private theorem n13072_8_27j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106173433,1132462080,by decide,by decide⟩ : ℚ) (⟨640159,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_27v (by simp) n13072_8_27t4
private theorem n13072_7_13j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691345099,707788800,by decide,by decide⟩ : ℚ) (⟨640159,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_26j4 n13072_8_27j4
private theorem n13072_6_6j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10801853,11059200,by decide,by decide⟩ : ℚ) (⟨640159,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_12j4 n13072_7_13j4
private theorem n13072_8_28j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640159,655360,by decide,by decide⟩ : ℚ) (⟨5531080571,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_28v (by simp) n13072_8_28t4
private theorem n13072_9_58j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5531080571,5662310400,by decide,by decide⟩ : ℚ) (⟨327770907,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_58v (by simp) n13072_9_58t4
private theorem n13072_9_59j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨327770907,335544320,by decide,by decide⟩ : ℚ) (⟨691398449,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_59v (by simp) n13072_9_59t4
private theorem n13072_8_29j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5531080571,5662310400,by decide,by decide⟩ : ℚ) (⟨691398449,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_58j4 n13072_9_59j4
private theorem n13072_7_14j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640159,655360,by decide,by decide⟩ : ℚ) (⟨691398449,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_28j4 n13072_8_29j4
private theorem n13072_9_60j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691398449,707788800,by decide,by decide⟩ : ℚ) (⟨8849985887,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_60v (by simp) n13072_9_60t4
private theorem n13072_9_61j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8849985887,9059696640,by decide,by decide⟩ : ℚ) (⟨204862771,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_61v (by simp) n13072_9_61t4
private theorem n13072_8_30j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691398449,707788800,by decide,by decide⟩ : ℚ) (⟨204862771,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_60j4 n13072_9_61j4
private theorem n13072_9_62j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204862771,209715200,by decide,by decide⟩ : ℚ) (⟨44250788033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_62v (by simp) n13072_9_62t4
private theorem n13072_9_63j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44250788033,45298483200,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_63v (by simp) n13072_9_63t4
private theorem n13072_8_31j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204862771,209715200,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_62j4 n13072_9_63j4
private theorem n13072_7_15j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691398449,707788800,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_30j4 n13072_8_31j4
private theorem n13072_6_7j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640159,655360,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_14j4 n13072_7_15j4
private theorem n13072_5_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10801853,11059200,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_6j4 n13072_6_7j4
private theorem n13072_4_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨50001,51200,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_2j4 n13072_5_3j4
private theorem n13072_3_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨33761,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_0j4 n13072_4_1j4
private theorem n13072_9_64j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨1638949933,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_64v (by simp) n13072_9_64t4
private theorem n13072_9_65j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1638949933,1677721600,by decide,by decide⟩ : ℚ) (⟨1106301971,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_65v (by simp) n13072_9_65t4
private theorem n13072_8_32j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨1106301971,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_64j4 n13072_9_65j4
private theorem n13072_9_66j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106301971,1132462080,by decide,by decide⟩ : ℚ) (⟨44252509861,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_66v (by simp) n13072_9_66t4
private theorem n13072_9_67j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44252509861,45298483200,by decide,by decide⟩ : ℚ) (⟨25609341,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_67v (by simp) n13072_9_67t4
private theorem n13072_8_33j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106301971,1132462080,by decide,by decide⟩ : ℚ) (⟨25609341,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_66j4 n13072_9_67j4
private theorem n13072_7_16j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨25609341,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_32j4 n13072_8_33j4
private theorem n13072_9_68j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25609341,26214400,by decide,by decide⟩ : ℚ) (⟨8850674599,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_68v (by simp) n13072_9_68t4
private theorem n13072_9_69j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8850674599,9059696640,by decide,by decide⟩ : ℚ) (⟨5531725637,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_69v (by simp) n13072_9_69t4
private theorem n13072_8_34j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25609341,26214400,by decide,by decide⟩ : ℚ) (⟨5531725637,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_68j4 n13072_9_69j4
private theorem n13072_9_70j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5531725637,5662310400,by decide,by decide⟩ : ℚ) (⟨327809167,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_70v (by simp) n13072_9_70t4
private theorem n13072_9_71j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨327809167,335544320,by decide,by decide⟩ : ℚ) (⟨86434903,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_71v (by simp) n13072_9_71t4
private theorem n13072_8_35j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5531725637,5662310400,by decide,by decide⟩ : ℚ) (⟨86434903,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_70j4 n13072_9_71j4
private theorem n13072_7_17j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25609341,26214400,by decide,by decide⟩ : ℚ) (⟨86434903,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_34j4 n13072_8_35j4
private theorem n13072_6_8j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨86434903,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_16j4 n13072_7_17j4
private theorem n13072_9_72j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86434903,88473600,by decide,by decide⟩ : ℚ) (⟨44255103463,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_72v (by simp) n13072_9_72t4
private theorem n13072_9_73j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44255103463,45298483200,by decide,by decide⟩ : ℚ) (⟨40977349,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_73v (by simp) n13072_9_73t4
private theorem n13072_8_36j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86434903,88473600,by decide,by decide⟩ : ℚ) (⟨40977349,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_72j4 n13072_9_73j4
private theorem n13072_9_74j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨40977349,41943040,by decide,by decide⟩ : ℚ) (⟨44255970701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_74v (by simp) n13072_9_74t4
private theorem n13072_9_75j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44255970701,45298483200,by decide,by decide⟩ : ℚ) (⟨27660253,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_75v (by simp) n13072_9_75t4
private theorem n13072_8_37j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨40977349,41943040,by decide,by decide⟩ : ℚ) (⟨27660253,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_74j4 n13072_9_75j4
private theorem n13072_7_18j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86434903,88473600,by decide,by decide⟩ : ℚ) (⟨27660253,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_36j4 n13072_8_37j4
private theorem n13072_9_76j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨27660253,28311552,by decide,by decide⟩ : ℚ) (⟨1639142193,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_76v (by simp) n13072_9_76t4
private theorem n13072_9_77j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1639142193,1677721600,by decide,by decide⟩ : ℚ) (⟨5532159241,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_77v (by simp) n13072_9_77t4
private theorem n13072_8_38j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨27660253,28311552,by decide,by decide⟩ : ℚ) (⟨5532159241,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_76j4 n13072_9_77j4
private theorem n13072_9_78j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5532159241,5662310400,by decide,by decide⟩ : ℚ) (⟨8851541789,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_78v (by simp) n13072_9_78t4
private theorem n13072_9_79j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8851541789,9059696640,by decide,by decide⟩ : ℚ) (⟨400193,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_79v (by simp) n13072_9_79t4
private theorem n13072_8_39j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5532159241,5662310400,by decide,by decide⟩ : ℚ) (⟨400193,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_78j4 n13072_9_79j4
private theorem n13072_7_19j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨27660253,28311552,by decide,by decide⟩ : ℚ) (⟨400193,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_38j4 n13072_8_39j4
private theorem n13072_6_9j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86434903,88473600,by decide,by decide⟩ : ℚ) (⟨400193,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_18j4 n13072_7_19j4
private theorem n13072_5_4j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨400193,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_8j4 n13072_6_9j4
private theorem n13072_9_80j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400193,409600,by decide,by decide⟩ : ℚ) (⟨8851715971,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_80v (by simp) n13072_9_80t4
private theorem n13072_9_81j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8851715971,9059696640,by decide,by decide⟩ : ℚ) (⟨5532376967,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_81v (by simp) n13072_9_81t4
private theorem n13072_8_40j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400193,409600,by decide,by decide⟩ : ℚ) (⟨5532376967,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_80j4 n13072_9_81j4
private theorem n13072_9_82j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5532376967,5662310400,by decide,by decide⟩ : ℚ) (⟨1639238959,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_82v (by simp) n13072_9_82t4
private theorem n13072_9_83j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1639238959,1677721600,by decide,by decide⟩ : ℚ) (⟨138312151,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_83v (by simp) n13072_9_83t4
private theorem n13072_8_41j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5532376967,5662310400,by decide,by decide⟩ : ℚ) (⟨138312151,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_82j4 n13072_9_83j4
private theorem n13072_7_20j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400193,409600,by decide,by decide⟩ : ℚ) (⟨138312151,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_40j4 n13072_8_41j4
private theorem n13072_9_84j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138312151,141557760,by decide,by decide⟩ : ℚ) (⟨44260325011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_84v (by simp) n13072_9_84t4
private theorem n13072_9_85j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44260325011,45298483200,by decide,by decide⟩ : ℚ) (⟨40982187,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_85v (by simp) n13072_9_85t4
private theorem n13072_8_42j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138312151,141557760,by decide,by decide⟩ : ℚ) (⟨40982187,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_84j4 n13072_9_85j4
private theorem n13072_9_86j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨40982187,41943040,by decide,by decide⟩ : ℚ) (⟨44261199161,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_86v (by simp) n13072_9_86t4
private theorem n13072_9_87j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44261199161,45298483200,by decide,by decide⟩ : ℚ) (⟨86448509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_87v (by simp) n13072_9_87t4
private theorem n13072_8_43j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨40982187,41943040,by decide,by decide⟩ : ℚ) (⟨86448509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_86j4 n13072_9_87j4
private theorem n13072_7_21j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138312151,141557760,by decide,by decide⟩ : ℚ) (⟨86448509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_42j4 n13072_8_43j4
private theorem n13072_6_10j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400193,409600,by decide,by decide⟩ : ℚ) (⟨86448509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_20j4 n13072_7_21j4
private theorem n13072_9_88j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86448509,88473600,by decide,by decide⟩ : ℚ) (⟨327867217,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_88v (by simp) n13072_9_88t4
private theorem n13072_9_89j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨327867217,335544320,by decide,by decide⟩ : ℚ) (⟨5532814027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_89v (by simp) n13072_9_89t4
private theorem n13072_8_44j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86448509,88473600,by decide,by decide⟩ : ℚ) (⟨5532814027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_88j4 n13072_9_89j4
private theorem n13072_9_90j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5532814027,5662310400,by decide,by decide⟩ : ℚ) (⟨8852590073,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_90v (by simp) n13072_9_90t4
private theorem n13072_9_91j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8852590073,9059696640,by decide,by decide⟩ : ℚ) (⟨25615387,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_91v (by simp) n13072_9_91t4
private theorem n13072_8_45j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5532814027,5662310400,by decide,by decide⟩ : ℚ) (⟨25615387,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_90j4 n13072_9_91j4
private theorem n13072_7_22j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86448509,88473600,by decide,by decide⟩ : ℚ) (⟨25615387,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_44j4 n13072_8_45j4
private theorem n13072_9_92j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25615387,26214400,by decide,by decide⟩ : ℚ) (⟨44263827323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_92v (by simp) n13072_9_92t4
private theorem n13072_9_93j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44263827323,45298483200,by decide,by decide⟩ : ℚ) (⟨1106606653,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_93v (by simp) n13072_9_93t4
private theorem n13072_8_46j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25615387,26214400,by decide,by decide⟩ : ℚ) (⟨1106606653,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_92j4 n13072_9_93j4
private theorem n13072_9_94j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106606653,1132462080,by decide,by decide⟩ : ℚ) (⟨1639433523,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_94v (by simp) n13072_9_94t4
private theorem n13072_9_95j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1639433523,1677721600,by decide,by decide⟩ : ℚ) (⟨270173,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_95v (by simp) n13072_9_95t4
private theorem n13072_8_47j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106606653,1132462080,by decide,by decide⟩ : ℚ) (⟨270173,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_94j4 n13072_9_95j4
private theorem n13072_7_23j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25615387,26214400,by decide,by decide⟩ : ℚ) (⟨270173,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_46j4 n13072_8_47j4
private theorem n13072_6_11j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86448509,88473600,by decide,by decide⟩ : ℚ) (⟨270173,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_22j4 n13072_7_23j4
private theorem n13072_5_5j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400193,409600,by decide,by decide⟩ : ℚ) (⟨270173,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_10j4 n13072_6_11j4
private theorem n13072_4_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨270173,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_4j4 n13072_5_5j4
private theorem n13072_9_96j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨270173,276480,by decide,by decide⟩ : ℚ) (⟨44265583711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_96v (by simp) n13072_9_96t4
private theorem n13072_9_97j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44265583711,45298483200,by decide,by decide⟩ : ℚ) (⟨204935293,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_97v (by simp) n13072_9_97t4
private theorem n13072_8_48j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨270173,276480,by decide,by decide⟩ : ℚ) (⟨204935293,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_96j4 n13072_9_97j4
private theorem n13072_9_98j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204935293,209715200,by decide,by decide⟩ : ℚ) (⟨8853292609,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_98v (by simp) n13072_9_98t4
private theorem n13072_9_99j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8853292609,9059696640,by decide,by decide⟩ : ℚ) (⟨691670359,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_99v (by simp) n13072_9_99t4
private theorem n13072_8_49j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204935293,209715200,by decide,by decide⟩ : ℚ) (⟨691670359,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_98j4 n13072_9_99j4
private theorem n13072_7_24j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨270173,276480,by decide,by decide⟩ : ℚ) (⟨691670359,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_48j4 n13072_8_49j4
private theorem n13072_9_100j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691670359,707788800,by decide,by decide⟩ : ℚ) (⟨65581249,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_100v (by simp) n13072_9_100t4
private theorem n13072_9_101j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨65581249,67108864,by decide,by decide⟩ : ℚ) (⟨5533472917,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_101v (by simp) n13072_9_101t4
private theorem n13072_8_50j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691670359,707788800,by decide,by decide⟩ : ℚ) (⟨5533472917,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_100j4 n13072_9_101j4
private theorem n13072_9_102j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5533472917,5662310400,by decide,by decide⟩ : ℚ) (⟨44268223753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_102v (by simp) n13072_9_102t4
private theorem n13072_9_103j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44268223753,45298483200,by decide,by decide⟩ : ℚ) (⟨640461,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_103v (by simp) n13072_9_103t4
private theorem n13072_8_51j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5533472917,5662310400,by decide,by decide⟩ : ℚ) (⟨640461,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_102j4 n13072_9_103j4
private theorem n13072_7_25j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691670359,707788800,by decide,by decide⟩ : ℚ) (⟨640461,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_50j4 n13072_8_51j4
private theorem n13072_6_12j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨270173,276480,by decide,by decide⟩ : ℚ) (⟨640461,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_24j4 n13072_7_25j4
private theorem n13072_9_104j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640461,655360,by decide,by decide⟩ : ℚ) (⟨44269105031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_104v (by simp) n13072_9_104t4
private theorem n13072_9_105j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44269105031,45298483200,by decide,by decide⟩ : ℚ) (⟨1106738647,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_105v (by simp) n13072_9_105t4
private theorem n13072_8_52j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640461,655360,by decide,by decide⟩ : ℚ) (⟨1106738647,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_104j4 n13072_9_105j4
private theorem n13072_9_106j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106738647,1132462080,by decide,by decide⟩ : ℚ) (⟨1639629143,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_106v (by simp) n13072_9_106t4
private theorem n13072_9_107j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1639629143,1677721600,by decide,by decide⟩ : ℚ) (⟨691725437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_107v (by simp) n13072_9_107t4
private theorem n13072_8_53j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106738647,1132462080,by decide,by decide⟩ : ℚ) (⟨691725437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_106j4 n13072_9_107j4
private theorem n13072_7_26j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640461,655360,by decide,by decide⟩ : ℚ) (⟨691725437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_52j4 n13072_8_53j4
private theorem n13072_9_108j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691725437,707788800,by decide,by decide⟩ : ℚ) (⟨8854173839,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_108v (by simp) n13072_9_108t4
private theorem n13072_9_109j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8854173839,9059696640,by decide,by decide⟩ : ℚ) (⟨204959771,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_109v (by simp) n13072_9_109t4
private theorem n13072_8_54j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691725437,707788800,by decide,by decide⟩ : ℚ) (⟨204959771,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_108j4 n13072_9_109j4
private theorem n13072_9_110j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204959771,209715200,by decide,by decide⟩ : ℚ) (⟨8854350397,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_110v (by simp) n13072_9_110t4
private theorem n13072_9_111j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8854350397,9059696640,by decide,by decide⟩ : ℚ) (⟨10808641,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_111v (by simp) n13072_9_111t4
private theorem n13072_8_55j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204959771,209715200,by decide,by decide⟩ : ℚ) (⟨10808641,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_110j4 n13072_9_111j4
private theorem n13072_7_27j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691725437,707788800,by decide,by decide⟩ : ℚ) (⟨10808641,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_54j4 n13072_8_55j4
private theorem n13072_6_13j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨640461,655360,by decide,by decide⟩ : ℚ) (⟨10808641,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_26j4 n13072_7_27j4
private theorem n13072_5_6j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨270173,276480,by decide,by decide⟩ : ℚ) (⟨10808641,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_12j4 n13072_6_13j4
private theorem n13072_9_112j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10808641,11059200,by decide,by decide⟩ : ℚ) (⟨1639727229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_112v (by simp) n13072_9_112t4
private theorem n13072_9_113j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1639727229,1677721600,by decide,by decide⟩ : ℚ) (⟨1106826923,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_113v (by simp) n13072_9_113t4
private theorem n13072_8_56j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10808641,11059200,by decide,by decide⟩ : ℚ) (⟨1106826923,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_112j4 n13072_9_113j4
private theorem n13072_9_114j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106826923,1132462080,by decide,by decide⟩ : ℚ) (⟨44273518741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_114v (by simp) n13072_9_114t4
private theorem n13072_9_115j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44273518741,45298483200,by decide,by decide⟩ : ℚ) (⟨5124301,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_115v (by simp) n13072_9_115t4
private theorem n13072_8_57j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1106826923,1132462080,by decide,by decide⟩ : ℚ) (⟨5124301,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_114j4 n13072_9_115j4
private theorem n13072_7_28j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10808641,11059200,by decide,by decide⟩ : ℚ) (⟨5124301,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_56j4 n13072_8_57j4
private theorem n13072_9_116j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5124301,5242880,by decide,by decide⟩ : ℚ) (⟨44274402611,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_116v (by simp) n13072_9_116t4
private theorem n13072_9_117j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44274402611,45298483200,by decide,by decide⟩ : ℚ) (⟨5534355581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_117v (by simp) n13072_9_117t4
private theorem n13072_8_58j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5124301,5242880,by decide,by decide⟩ : ℚ) (⟨5534355581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_116j4 n13072_9_117j4
private theorem n13072_9_118j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5534355581,5662310400,by decide,by decide⟩ : ℚ) (⟨327965087,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_118v (by simp) n13072_9_118t4
private theorem n13072_9_119j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨327965087,335544320,by decide,by decide⟩ : ℚ) (⟨86476033,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_119v (by simp) n13072_9_119t4
private theorem n13072_8_59j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5534355581,5662310400,by decide,by decide⟩ : ℚ) (⟨86476033,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_118j4 n13072_9_119j4
private theorem n13072_7_29j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5124301,5242880,by decide,by decide⟩ : ℚ) (⟨86476033,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_58j4 n13072_8_59j4
private theorem n13072_6_14j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10808641,11059200,by decide,by decide⟩ : ℚ) (⟨86476033,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_28j4 n13072_7_29j4
private theorem n13072_9_120j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86476033,88473600,by decide,by decide⟩ : ℚ) (⟨8855234219,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_120v (by simp) n13072_9_120t4
private theorem n13072_9_121j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8855234219,9059696640,by decide,by decide⟩ : ℚ) (⟨204984321,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_121v (by simp) n13072_9_121t4
private theorem n13072_8_60j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86476033,88473600,by decide,by decide⟩ : ℚ) (⟨204984321,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_120j4 n13072_9_121j4
private theorem n13072_9_122j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204984321,209715200,by decide,by decide⟩ : ℚ) (⟨44277055613,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_122v (by simp) n13072_9_122t4
private theorem n13072_9_123j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44277055613,45298483200,by decide,by decide⟩ : ℚ) (⟨138367181,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_123v (by simp) n13072_9_123t4
private theorem n13072_8_61j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨204984321,209715200,by decide,by decide⟩ : ℚ) (⟨138367181,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_122j4 n13072_9_123j4
private theorem n13072_7_30j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86476033,88473600,by decide,by decide⟩ : ℚ) (⟨138367181,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_60j4 n13072_8_61j4
private theorem n13072_9_124j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138367181,141557760,by decide,by decide⟩ : ℚ) (⟨1639923713,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_124v (by simp) n13072_9_124t4
private theorem n13072_9_125j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1639923713,1677721600,by decide,by decide⟩ : ℚ) (⟨221391913,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_125v (by simp) n13072_9_125t4
private theorem n13072_8_62j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138367181,141557760,by decide,by decide⟩ : ℚ) (⟨221391913,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_124j4 n13072_9_125j4
private theorem n13072_9_126j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨221391913,226492416,by decide,by decide⟩ : ℚ) (⟨44278824961,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_126v (by simp) n13072_9_126t4
private theorem n13072_9_127j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44278824961,45298483200,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_127v (by simp) n13072_9_127t4
private theorem n13072_8_63j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨221391913,226492416,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_126j4 n13072_9_127j4
private theorem n13072_7_31j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138367181,141557760,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_62j4 n13072_8_63j4
private theorem n13072_6_15j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86476033,88473600,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_30j4 n13072_7_31j4
private theorem n13072_5_7j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10808641,11059200,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_14j4 n13072_6_15j4
private theorem n13072_4_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨270173,276480,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_6j4 n13072_5_7j4
private theorem n13072_3_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨33761,34560,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_2j4 n13072_4_3j4
private theorem n13072_2_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨391,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_3_0j4 n13072_3_1j4
private theorem n13072_9_128j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨8855941939,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_128v (by simp) n13072_9_128t4
private theorem n13072_9_129j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8855941939,9059696640,by decide,by decide⟩ : ℚ) (⟨5535019007,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_129v (by simp) n13072_9_129t4
private theorem n13072_8_64j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨5535019007,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_128j4 n13072_9_129j4
private theorem n13072_9_130j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5535019007,5662310400,by decide,by decide⟩ : ℚ) (⟨328004403,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_130v (by simp) n13072_9_130t4
private theorem n13072_9_131j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328004403,335544320,by decide,by decide⟩ : ℚ) (⟨691891199,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_131v (by simp) n13072_9_131t4
private theorem n13072_8_65j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5535019007,5662310400,by decide,by decide⟩ : ℚ) (⟨691891199,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_130j4 n13072_9_131j4
private theorem n13072_7_32j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨691891199,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_64j4 n13072_8_65j4
private theorem n13072_9_132j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691891199,707788800,by decide,by decide⟩ : ℚ) (⟨44281479043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_132v (by simp) n13072_9_132t4
private theorem n13072_9_133j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44281479043,45298483200,by decide,by decide⟩ : ℚ) (⟨41001779,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_133v (by simp) n13072_9_133t4
private theorem n13072_8_66j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691891199,707788800,by decide,by decide⟩ : ℚ) (⟨41001779,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_132j4 n13072_9_133j4
private theorem n13072_9_134j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41001779,41943040,by decide,by decide⟩ : ℚ) (⟨44282363561,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_134v (by simp) n13072_9_134t4
private theorem n13072_9_135j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44282363561,45298483200,by decide,by decide⟩ : ℚ) (⟨17297971,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_135v (by simp) n13072_9_135t4
private theorem n13072_8_67j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41001779,41943040,by decide,by decide⟩ : ℚ) (⟨17297971,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_134j4 n13072_9_135j4
private theorem n13072_7_33j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨691891199,707788800,by decide,by decide⟩ : ℚ) (⟨17297971,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_66j4 n13072_8_67j4
private theorem n13072_6_16j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨17297971,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_32j4 n13072_7_33j4
private theorem n13072_9_136j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17297971,17694720,by decide,by decide⟩ : ℚ) (⟨1640120293,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_136v (by simp) n13072_9_136t4
private theorem n13072_9_137j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1640120293,1677721600,by decide,by decide⟩ : ℚ) (⟨5535461251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_137v (by simp) n13072_9_137t4
private theorem n13072_8_68j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17297971,17694720,by decide,by decide⟩ : ℚ) (⟨5535461251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_136j4 n13072_9_137j4
private theorem n13072_9_138j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5535461251,5662310400,by decide,by decide⟩ : ℚ) (⟨8856826409,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_138v (by simp) n13072_9_138t4
private theorem n13072_9_139j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8856826409,9059696640,by decide,by decide⟩ : ℚ) (⟨25627647,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_139v (by simp) n13072_9_139t4
private theorem n13072_8_69j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5535461251,5662310400,by decide,by decide⟩ : ℚ) (⟨25627647,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_138j4 n13072_9_139j4
private theorem n13072_7_34j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17297971,17694720,by decide,by decide⟩ : ℚ) (⟨25627647,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_68j4 n13072_8_69j4
private theorem n13072_9_140j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25627647,26214400,by decide,by decide⟩ : ℚ) (⟨8857003183,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_140v (by simp) n13072_9_140t4
private theorem n13072_9_141j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8857003183,9059696640,by decide,by decide⟩ : ℚ) (⟨5535682217,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_141v (by simp) n13072_9_141t4
private theorem n13072_8_70j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25627647,26214400,by decide,by decide⟩ : ℚ) (⟨5535682217,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_140j4 n13072_9_141j4
private theorem n13072_9_142j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5535682217,5662310400,by decide,by decide⟩ : ℚ) (⟨1640218499,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_142v (by simp) n13072_9_142t4
private theorem n13072_9_143j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1640218499,1677721600,by decide,by decide⟩ : ℚ) (⟨2162419,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_143v (by simp) n13072_9_143t4
private theorem n13072_8_71j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5535682217,5662310400,by decide,by decide⟩ : ℚ) (⟨2162419,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_142j4 n13072_9_143j4
private theorem n13072_7_35j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25627647,26214400,by decide,by decide⟩ : ℚ) (⟨2162419,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_70j4 n13072_8_71j4
private theorem n13072_6_17j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17297971,17694720,by decide,by decide⟩ : ℚ) (⟨2162419,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_34j4 n13072_7_35j4
private theorem n13072_5_8j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨2162419,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_16j4 n13072_6_17j4
private theorem n13072_9_144j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2162419,2211840,by decide,by decide⟩ : ℚ) (⟨44286782671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_144v (by simp) n13072_9_144t4
private theorem n13072_9_145j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44286782671,45298483200,by decide,by decide⟩ : ℚ) (⟨41006689,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_145v (by simp) n13072_9_145t4
private theorem n13072_8_72j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2162419,2211840,by decide,by decide⟩ : ℚ) (⟨41006689,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_144j4 n13072_9_145j4
private theorem n13072_9_146j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41006689,41943040,by decide,by decide⟩ : ℚ) (⟨44287665461,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_146v (by simp) n13072_9_146t4
private theorem n13072_9_147j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44287665461,45298483200,by decide,by decide⟩ : ℚ) (⟨692001667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_147v (by simp) n13072_9_147t4
private theorem n13072_8_73j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41006689,41943040,by decide,by decide⟩ : ℚ) (⟨692001667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_146j4 n13072_9_147j4
private theorem n13072_7_36j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2162419,2211840,by decide,by decide⟩ : ℚ) (⟨692001667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_72j4 n13072_8_73j4
private theorem n13072_9_148j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692001667,707788800,by decide,by decide⟩ : ℚ) (⟨328063317,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_148v (by simp) n13072_9_148t4
private theorem n13072_9_149j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328063317,335544320,by decide,by decide⟩ : ℚ) (⟨5536123597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_149v (by simp) n13072_9_149t4
private theorem n13072_8_74j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692001667,707788800,by decide,by decide⟩ : ℚ) (⟨5536123597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_148j4 n13072_9_149j4
private theorem n13072_9_150j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5536123597,5662310400,by decide,by decide⟩ : ℚ) (⟨1771577185,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_150v (by simp) n13072_9_150t4
private theorem n13072_9_151j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1771577185,1811939328,by decide,by decide⟩ : ℚ) (⟨3203839,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_151v (by simp) n13072_9_151t4
private theorem n13072_8_75j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5536123597,5662310400,by decide,by decide⟩ : ℚ) (⟨3203839,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_150j4 n13072_9_151j4
private theorem n13072_7_37j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692001667,707788800,by decide,by decide⟩ : ℚ) (⟨3203839,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_74j4 n13072_8_75j4
private theorem n13072_6_18j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2162419,2211840,by decide,by decide⟩ : ℚ) (⟨3203839,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_36j4 n13072_7_37j4
private theorem n13072_9_152j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3203839,3276800,by decide,by decide⟩ : ℚ) (⟨44290310903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_152v (by simp) n13072_9_152t4
private theorem n13072_9_153j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44290310903,45298483200,by decide,by decide⟩ : ℚ) (⟨1107268783,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_153v (by simp) n13072_9_153t4
private theorem n13072_8_76j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3203839,3276800,by decide,by decide⟩ : ℚ) (⟨1107268783,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_152j4 n13072_9_153j4
private theorem n13072_9_154j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107268783,1132462080,by decide,by decide⟩ : ℚ) (⟨1640414503,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_154v (by simp) n13072_9_154t4
private theorem n13072_9_155j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1640414503,1677721600,by decide,by decide⟩ : ℚ) (⟨138411349,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_155v (by simp) n13072_9_155t4
private theorem n13072_8_77j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107268783,1132462080,by decide,by decide⟩ : ℚ) (⟨138411349,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_154j4 n13072_9_155j4
private theorem n13072_7_38j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3203839,3276800,by decide,by decide⟩ : ℚ) (⟨138411349,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_76j4 n13072_8_77j4
private theorem n13072_9_156j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138411349,141557760,by decide,by decide⟩ : ℚ) (⟨44292071611,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_156v (by simp) n13072_9_156t4
private theorem n13072_9_157j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44292071611,45298483200,by decide,by decide⟩ : ℚ) (⟨205057923,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_157v (by simp) n13072_9_157t4
private theorem n13072_8_78j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138411349,141557760,by decide,by decide⟩ : ℚ) (⟨205057923,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_156j4 n13072_9_157j4
private theorem n13072_9_158j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205057923,209715200,by decide,by decide⟩ : ℚ) (⟨8858590189,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_158v (by simp) n13072_9_158t4
private theorem n13072_9_159j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8858590189,9059696640,by decide,by decide⟩ : ℚ) (⟨1351727,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_159v (by simp) n13072_9_159t4
private theorem n13072_8_79j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205057923,209715200,by decide,by decide⟩ : ℚ) (⟨1351727,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_158j4 n13072_9_159j4
private theorem n13072_7_39j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138411349,141557760,by decide,by decide⟩ : ℚ) (⟨1351727,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_78j4 n13072_8_79j4
private theorem n13072_6_19j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3203839,3276800,by decide,by decide⟩ : ℚ) (⟨1351727,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_38j4 n13072_7_39j4
private theorem n13072_5_9j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2162419,2211840,by decide,by decide⟩ : ℚ) (⟨1351727,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_18j4 n13072_6_19j4
private theorem n13072_4_4j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨1351727,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_8j4 n13072_5_9j4
private theorem n13072_9_160j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1351727,1382400,by decide,by decide⟩ : ℚ) (⟨328102441,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_160v (by simp) n13072_9_160t4
private theorem n13072_9_161j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328102441,335544320,by decide,by decide⟩ : ℚ) (⟨5536783567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_161v (by simp) n13072_9_161t4
private theorem n13072_8_80j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1351727,1382400,by decide,by decide⟩ : ℚ) (⟨5536783567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_160j4 n13072_9_161j4
private theorem n13072_9_162j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5536783567,5662310400,by decide,by decide⟩ : ℚ) (⟨44294707333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_162v (by simp) n13072_9_162t4
private theorem n13072_9_163j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44294707333,45298483200,by decide,by decide⟩ : ℚ) (⟨5126753,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_163v (by simp) n13072_9_163t4
private theorem n13072_8_81j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5536783567,5662310400,by decide,by decide⟩ : ℚ) (⟨5126753,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_162j4 n13072_9_163j4
private theorem n13072_7_40j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1351727,1382400,by decide,by decide⟩ : ℚ) (⟨5126753,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_80j4 n13072_8_81j4
private theorem n13072_9_164j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5126753,5242880,by decide,by decide⟩ : ℚ) (⟨44295584291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_164v (by simp) n13072_9_164t4
private theorem n13072_9_165j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44295584291,45298483200,by decide,by decide⟩ : ℚ) (⟨1107400561,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_165v (by simp) n13072_9_165t4
private theorem n13072_8_82j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5126753,5242880,by decide,by decide⟩ : ℚ) (⟨1107400561,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_164j4 n13072_9_165j4
private theorem n13072_9_166j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107400561,1132462080,by decide,by decide⟩ : ℚ) (⟨1640609643,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_166v (by simp) n13072_9_166t4
private theorem n13072_9_167j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1640609643,1677721600,by decide,by decide⟩ : ℚ) (⟨86517379,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_167v (by simp) n13072_9_167t4
private theorem n13072_8_83j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107400561,1132462080,by decide,by decide⟩ : ℚ) (⟨86517379,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_166j4 n13072_9_167j4
private theorem n13072_7_41j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5126753,5242880,by decide,by decide⟩ : ℚ) (⟨86517379,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_82j4 n13072_8_83j4
private theorem n13072_6_20j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1351727,1382400,by decide,by decide⟩ : ℚ) (⟨86517379,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_40j4 n13072_7_41j4
private theorem n13072_9_168j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86517379,88473600,by decide,by decide⟩ : ℚ) (⟨8859467099,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_168v (by simp) n13072_9_168t4
private theorem n13072_9_169j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8859467099,9059696640,by decide,by decide⟩ : ℚ) (⟨205082281,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_169v (by simp) n13072_9_169t4
private theorem n13072_8_84j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86517379,88473600,by decide,by decide⟩ : ℚ) (⟨205082281,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_168j4 n13072_9_169j4
private theorem n13072_9_170j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205082281,209715200,by decide,by decide⟩ : ℚ) (⟨8859641929,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_170v (by simp) n13072_9_170t4
private theorem n13072_9_171j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8859641929,9059696640,by decide,by decide⟩ : ℚ) (⟨692166349,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_171v (by simp) n13072_9_171t4
private theorem n13072_8_85j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205082281,209715200,by decide,by decide⟩ : ℚ) (⟨692166349,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_170j4 n13072_9_171j4
private theorem n13072_7_42j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86517379,88473600,by decide,by decide⟩ : ℚ) (⟨692166349,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_84j4 n13072_8_85j4
private theorem n13072_9_172j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692166349,707788800,by decide,by decide⟩ : ℚ) (⟨1640706769,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_172v (by simp) n13072_9_172t4
private theorem n13072_9_173j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1640706769,1677721600,by decide,by decide⟩ : ℚ) (⟨1107487973,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_173v (by simp) n13072_9_173t4
private theorem n13072_8_86j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692166349,707788800,by decide,by decide⟩ : ℚ) (⟨1107487973,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_172j4 n13072_9_173j4
private theorem n13072_9_174j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107487973,1132462080,by decide,by decide⟩ : ℚ) (⟨44299954801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_174v (by simp) n13072_9_174t4
private theorem n13072_9_175j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44299954801,45298483200,by decide,by decide⟩ : ℚ) (⟨16023,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_175v (by simp) n13072_9_175t4
private theorem n13072_8_87j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107487973,1132462080,by decide,by decide⟩ : ℚ) (⟨16023,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_174j4 n13072_9_175j4
private theorem n13072_7_43j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692166349,707788800,by decide,by decide⟩ : ℚ) (⟨16023,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_86j4 n13072_8_87j4
private theorem n13072_6_21j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86517379,88473600,by decide,by decide⟩ : ℚ) (⟨16023,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_42j4 n13072_7_43j4
private theorem n13072_5_10j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1351727,1382400,by decide,by decide⟩ : ℚ) (⟨16023,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_20j4 n13072_6_21j4
private theorem n13072_9_176j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨16023,16384,by decide,by decide⟩ : ℚ) (⟨44300825711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_176v (by simp) n13072_9_176t4
private theorem n13072_9_177j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44300825711,45298483200,by decide,by decide⟩ : ℚ) (⟨5537657591,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_177v (by simp) n13072_9_177t4
private theorem n13072_8_88j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨16023,16384,by decide,by decide⟩ : ℚ) (⟨5537657591,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_176j4 n13072_9_177j4
private theorem n13072_9_178j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5537657591,5662310400,by decide,by decide⟩ : ℚ) (⟨328160707,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_178v (by simp) n13072_9_178t4
private theorem n13072_9_179j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328160707,335544320,by decide,by decide⟩ : ℚ) (⟨692220779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_179v (by simp) n13072_9_179t4
private theorem n13072_8_89j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5537657591,5662310400,by decide,by decide⟩ : ℚ) (⟨692220779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_178j4 n13072_9_179j4
private theorem n13072_7_44j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨16023,16384,by decide,by decide⟩ : ℚ) (⟨692220779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_88j4 n13072_8_89j4
private theorem n13072_9_180j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692220779,707788800,by decide,by decide⟩ : ℚ) (⟨8860512791,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_180v (by simp) n13072_9_180t4
private theorem n13072_9_181j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8860512791,9059696640,by decide,by decide⟩ : ℚ) (⟨205106471,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_181v (by simp) n13072_9_181t4
private theorem n13072_8_90j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692220779,707788800,by decide,by decide⟩ : ℚ) (⟨205106471,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_180j4 n13072_9_181j4
private theorem n13072_9_182j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205106471,209715200,by decide,by decide⟩ : ℚ) (⟨44303431193,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_182v (by simp) n13072_9_182t4
private theorem n13072_9_183j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44303431193,45298483200,by decide,by decide⟩ : ℚ) (⟨17306197,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_183v (by simp) n13072_9_183t4
private theorem n13072_8_91j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205106471,209715200,by decide,by decide⟩ : ℚ) (⟨17306197,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_182j4 n13072_9_183j4
private theorem n13072_7_45j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692220779,707788800,by decide,by decide⟩ : ℚ) (⟨17306197,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_90j4 n13072_8_91j4
private theorem n13072_6_22j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨16023,16384,by decide,by decide⟩ : ℚ) (⟨17306197,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_44j4 n13072_7_45j4
private theorem n13072_9_184j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17306197,17694720,by decide,by decide⟩ : ℚ) (⟨1640899893,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_184v (by simp) n13072_9_184t4
private theorem n13072_9_185j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1640899893,1677721600,by decide,by decide⟩ : ℚ) (⟨1107618239,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_185v (by simp) n13072_9_185t4
private theorem n13072_8_92j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17306197,17694720,by decide,by decide⟩ : ℚ) (⟨1107618239,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_184j4 n13072_9_185j4
private theorem n13072_9_186j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107618239,1132462080,by decide,by decide⟩ : ℚ) (⟨44305161661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_186v (by simp) n13072_9_186t4
private theorem n13072_9_187j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44305161661,45298483200,by decide,by decide⟩ : ℚ) (⟨25639811,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_187v (by simp) n13072_9_187t4
private theorem n13072_8_93j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107618239,1132462080,by decide,by decide⟩ : ℚ) (⟨25639811,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_186j4 n13072_9_187j4
private theorem n13072_7_46j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17306197,17694720,by decide,by decide⟩ : ℚ) (⟨25639811,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_92j4 n13072_8_93j4
private theorem n13072_9_188j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25639811,26214400,by decide,by decide⟩ : ℚ) (⟨8861204959,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_188v (by simp) n13072_9_188t4
private theorem n13072_9_189j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8861204959,9059696640,by decide,by decide⟩ : ℚ) (⟨5538306977,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_189v (by simp) n13072_9_189t4
private theorem n13072_8_94j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25639811,26214400,by decide,by decide⟩ : ℚ) (⟨5538306977,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_188j4 n13072_9_189j4
private theorem n13072_9_190j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5538306977,5662310400,by decide,by decide⟩ : ℚ) (⟨328199159,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_190v (by simp) n13072_9_190t4
private theorem n13072_9_191j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328199159,335544320,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_191v (by simp) n13072_9_191t4
private theorem n13072_8_95j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5538306977,5662310400,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_190j4 n13072_9_191j4
private theorem n13072_7_47j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25639811,26214400,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_94j4 n13072_8_95j4
private theorem n13072_6_23j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17306197,17694720,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_46j4 n13072_7_47j4
private theorem n13072_5_11j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨16023,16384,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_22j4 n13072_6_23j4
private theorem n13072_4_5j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1351727,1382400,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_10j4 n13072_5_11j4
private theorem n13072_3_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨169019,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_4j4 n13072_4_5j4
private theorem n13072_9_192j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨44307746623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_192v (by simp) n13072_9_192t4
private theorem n13072_9_193j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44307746623,45298483200,by decide,by decide⟩ : ℚ) (⟨41026089,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_193v (by simp) n13072_9_193t4
private theorem n13072_8_96j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨41026089,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_192j4 n13072_9_193j4
private theorem n13072_9_194j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41026089,41943040,by decide,by decide⟩ : ℚ) (⟨44308605221,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_194v (by simp) n13072_9_194t4
private theorem n13072_9_195j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44308605221,45298483200,by decide,by decide⟩ : ℚ) (⟨138465731,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_195v (by simp) n13072_9_195t4
private theorem n13072_8_97j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41026089,41943040,by decide,by decide⟩ : ℚ) (⟨138465731,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_194j4 n13072_9_195j4
private theorem n13072_7_48j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨138465731,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_96j4 n13072_8_97j4
private theorem n13072_9_196j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138465731,141557760,by decide,by decide⟩ : ℚ) (⟨1641091193,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_196v (by simp) n13072_9_196t4
private theorem n13072_9_197j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1641091193,1677721600,by decide,by decide⟩ : ℚ) (⟨5538736261,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_197v (by simp) n13072_9_197t4
private theorem n13072_8_98j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138465731,141557760,by decide,by decide⟩ : ℚ) (⟨5538736261,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_196j4 n13072_9_197j4
private theorem n13072_9_198j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5538736261,5662310400,by decide,by decide⟩ : ℚ) (⟨8862063509,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_198v (by simp) n13072_9_198t4
private theorem n13072_9_199j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8862063509,9059696640,by decide,by decide⟩ : ℚ) (⟨3205349,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_199v (by simp) n13072_9_199t4
private theorem n13072_8_99j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5538736261,5662310400,by decide,by decide⟩ : ℚ) (⟨3205349,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_198j4 n13072_9_199j4
private theorem n13072_7_49j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138465731,141557760,by decide,by decide⟩ : ℚ) (⟨3205349,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_98j4 n13072_8_99j4
private theorem n13072_6_24j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨3205349,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_48j4 n13072_7_49j4
private theorem n13072_9_200j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3205349,3276800,by decide,by decide⟩ : ℚ) (⟨1772446847,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_200v (by simp) n13072_9_200t4
private theorem n13072_9_201j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1772446847,1811939328,by decide,by decide⟩ : ℚ) (⟨5538949667,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_201v (by simp) n13072_9_201t4
private theorem n13072_8_100j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3205349,3276800,by decide,by decide⟩ : ℚ) (⟨5538949667,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_200j4 n13072_9_201j4
private theorem n13072_9_202j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5538949667,5662310400,by decide,by decide⟩ : ℚ) (⟨1641186039,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_202v (by simp) n13072_9_202t4
private theorem n13072_9_203j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1641186039,1677721600,by decide,by decide⟩ : ℚ) (⟨138476401,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_203v (by simp) n13072_9_203t4
private theorem n13072_8_101j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5538949667,5662310400,by decide,by decide⟩ : ℚ) (⟨138476401,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_202j4 n13072_9_203j4
private theorem n13072_7_50j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3205349,3276800,by decide,by decide⟩ : ℚ) (⟨138476401,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_100j4 n13072_8_101j4
private theorem n13072_9_204j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138476401,141557760,by decide,by decide⟩ : ℚ) (⟨44312873131,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_204v (by simp) n13072_9_204t4
private theorem n13072_9_205j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44312873131,45298483200,by decide,by decide⟩ : ℚ) (⟨41030831,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_205v (by simp) n13072_9_205t4
private theorem n13072_8_102j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138476401,141557760,by decide,by decide⟩ : ℚ) (⟨41030831,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_204j4 n13072_9_205j4
private theorem n13072_9_206j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41030831,41943040,by decide,by decide⟩ : ℚ) (⟨44313721361,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_206v (by simp) n13072_9_206t4
private theorem n13072_9_207j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44313721361,45298483200,by decide,by decide⟩ : ℚ) (⟨10818883,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_207v (by simp) n13072_9_207t4
private theorem n13072_8_103j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41030831,41943040,by decide,by decide⟩ : ℚ) (⟨10818883,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_206j4 n13072_9_207j4
private theorem n13072_7_51j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138476401,141557760,by decide,by decide⟩ : ℚ) (⟨10818883,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_102j4 n13072_8_103j4
private theorem n13072_6_25j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3205349,3276800,by decide,by decide⟩ : ℚ) (⟨10818883,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_50j4 n13072_7_51j4
private theorem n13072_5_12j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨10818883,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_24j4 n13072_6_25j4
private theorem n13072_9_208j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10818883,11059200,by decide,by decide⟩ : ℚ) (⟨328256057,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_208v (by simp) n13072_9_208t4
private theorem n13072_9_209j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328256057,335544320,by decide,by decide⟩ : ℚ) (⟨5539373767,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_209v (by simp) n13072_9_209t4
private theorem n13072_8_104j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10818883,11059200,by decide,by decide⟩ : ℚ) (⟨5539373767,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_208j4 n13072_9_209j4
private theorem n13072_9_210j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5539373767,5662310400,by decide,by decide⟩ : ℚ) (⟨8863082417,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_210v (by simp) n13072_9_210t4
private theorem n13072_9_211j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8863082417,9059696640,by decide,by decide⟩ : ℚ) (⟨25645737,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_211v (by simp) n13072_9_211t4
private theorem n13072_8_105j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5539373767,5662310400,by decide,by decide⟩ : ℚ) (⟨25645737,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_210j4 n13072_9_211j4
private theorem n13072_7_52j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10818883,11059200,by decide,by decide⟩ : ℚ) (⟨25645737,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_104j4 n13072_8_105j4
private theorem n13072_9_212j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25645737,26214400,by decide,by decide⟩ : ℚ) (⟨44316254483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_212v (by simp) n13072_9_212t4
private theorem n13072_9_213j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44316254483,45298483200,by decide,by decide⟩ : ℚ) (⟨1107916873,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_213v (by simp) n13072_9_213t4
private theorem n13072_8_106j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25645737,26214400,by decide,by decide⟩ : ℚ) (⟨1107916873,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_212j4 n13072_9_213j4
private theorem n13072_8_107j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1107916873,1132462080,by decide,by decide⟩ : ℚ) (⟨17311529,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_107v (by simp) n13072_8_107t4
private theorem n13072_7_53j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25645737,26214400,by decide,by decide⟩ : ℚ) (⟨17311529,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_106j4 n13072_8_107j4
private theorem n13072_6_26j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10818883,11059200,by decide,by decide⟩ : ℚ) (⟨17311529,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_52j4 n13072_7_53j4
private theorem n13072_8_108j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17311529,17694720,by decide,by decide⟩ : ℚ) (⟨205177553,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_108v (by simp) n13072_8_108t4
private theorem n13072_8_109j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205177553,209715200,by decide,by decide⟩ : ℚ) (⟨692487289,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_109v (by simp) n13072_8_109t4
private theorem n13072_7_54j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17311529,17694720,by decide,by decide⟩ : ℚ) (⟨692487289,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_108j4 n13072_8_109j4
private theorem n13072_8_110j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692487289,707788800,by decide,by decide⟩ : ℚ) (⟨5540002417,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_110v (by simp) n13072_8_110t4
private theorem n13072_8_111j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5540002417,5662310400,by decide,by decide⟩ : ℚ) (⟨10019,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_111v (by simp) n13072_8_111t4
private theorem n13072_7_55j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692487289,707788800,by decide,by decide⟩ : ℚ) (⟨10019,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_110j4 n13072_8_111j4
private theorem n13072_6_27j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17311529,17694720,by decide,by decide⟩ : ℚ) (⟨10019,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_54j4 n13072_7_55j4
private theorem n13072_5_13j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10818883,11059200,by decide,by decide⟩ : ℚ) (⟨10019,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_26j4 n13072_6_27j4
private theorem n13072_4_6j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨10019,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_12j4 n13072_5_13j4
private theorem n13072_8_112j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10019,10240,by decide,by decide⟩ : ℚ) (⟨221608391,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_112v (by simp) n13072_8_112t4
private theorem n13072_8_113j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨221608391,226492416,by decide,by decide⟩ : ℚ) (⟨692539127,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_113v (by simp) n13072_8_113t4
private theorem n13072_7_56j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10019,10240,by decide,by decide⟩ : ℚ) (⟨692539127,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_112j4 n13072_8_113j4
private theorem n13072_8_114j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692539127,707788800,by decide,by decide⟩ : ℚ) (⟨205200591,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_114v (by simp) n13072_8_114t4
private theorem n13072_8_115j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205200591,209715200,by decide,by decide⟩ : ℚ) (⟨86570603,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_115v (by simp) n13072_8_115t4
private theorem n13072_7_57j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692539127,707788800,by decide,by decide⟩ : ℚ) (⟨86570603,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_114j4 n13072_8_115j4
private theorem n13072_6_28j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10019,10240,by decide,by decide⟩ : ℚ) (⟨86570603,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_56j4 n13072_7_57j4
private theorem n13072_8_116j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86570603,88473600,by decide,by decide⟩ : ℚ) (⟨1108124183,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_116v (by simp) n13072_8_116t4
private theorem n13072_8_117j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1108124183,1132462080,by decide,by decide⟩ : ℚ) (⟨5130299,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_117v (by simp) n13072_8_117t4
private theorem n13072_7_58j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86570603,88473600,by decide,by decide⟩ : ℚ) (⟨5130299,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_116j4 n13072_8_117j4
private theorem n13072_8_118j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5130299,5242880,by decide,by decide⟩ : ℚ) (⟨5540824601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_118v (by simp) n13072_8_118t4
private theorem n13072_8_119j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5540824601,5662310400,by decide,by decide⟩ : ℚ) (⟨10822121,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_119v (by simp) n13072_8_119t4
private theorem n13072_7_59j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5130299,5242880,by decide,by decide⟩ : ℚ) (⟨10822121,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_118j4 n13072_8_119j4
private theorem n13072_6_29j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86570603,88473600,by decide,by decide⟩ : ℚ) (⟨10822121,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_58j4 n13072_7_59j4
private theorem n13072_5_14j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10019,10240,by decide,by decide⟩ : ℚ) (⟨10822121,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_28j4 n13072_6_29j4
private theorem n13072_8_120j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10822121,11059200,by decide,by decide⟩ : ℚ) (⟨205223221,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_120v (by simp) n13072_8_120t4
private theorem n13072_8_121j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205223221,209715200,by decide,by decide⟩ : ℚ) (⟨138528191,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_121v (by simp) n13072_8_121t4
private theorem n13072_7_60j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10822121,11059200,by decide,by decide⟩ : ℚ) (⟨138528191,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_120j4 n13072_8_121j4
private theorem n13072_8_122j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138528191,141557760,by decide,by decide⟩ : ℚ) (⟨1108245593,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_122v (by simp) n13072_8_122t4
private theorem n13072_8_123j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1108245593,1132462080,by decide,by decide⟩ : ℚ) (⟨3206787,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_123v (by simp) n13072_8_123t4
private theorem n13072_7_61j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138528191,141557760,by decide,by decide⟩ : ℚ) (⟨3206787,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_122j4 n13072_8_123j4
private theorem n13072_6_30j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10822121,11059200,by decide,by decide⟩ : ℚ) (⟨3206787,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_60j4 n13072_7_61j4
private theorem n13072_8_124j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3206787,3276800,by decide,by decide⟩ : ℚ) (⟨5541427547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_124v (by simp) n13072_8_124t4
private theorem n13072_8_125j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5541427547,5662310400,by decide,by decide⟩ : ℚ) (⟨692690849,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_125v (by simp) n13072_8_125t4
private theorem n13072_7_62j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3206787,3276800,by decide,by decide⟩ : ℚ) (⟨692690849,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_124j4 n13072_8_125j4
private theorem n13072_8_126j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692690849,707788800,by decide,by decide⟩ : ℚ) (⟨41049079,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_126v (by simp) n13072_8_126t4
private theorem n13072_8_127j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41049079,41943040,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_127v (by simp) n13072_8_127t4
private theorem n13072_7_63j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692690849,707788800,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_126j4 n13072_8_127j4
private theorem n13072_6_31j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3206787,3276800,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_62j4 n13072_7_63j4
private theorem n13072_5_15j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10822121,11059200,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_30j4 n13072_6_31j4
private theorem n13072_4_7j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10019,10240,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_14j4 n13072_5_15j4
private theorem n13072_3_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169019,172800,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_6j4 n13072_4_7j4
private theorem n13072_2_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨391,400,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_3_2j4 n13072_3_3j4
private theorem n13072_1_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨1057,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_2_0j4 n13072_2_1j4
private theorem n13072_2_2j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_2_2v (by simp) n13072_2_2t5
private theorem n13072_8_128j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨5541822271,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_128v (by simp) n13072_8_128t4
private theorem n13072_8_129j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5541822271,5662310400,by decide,by decide⟩ : ℚ) (⟨25657037,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_129v (by simp) n13072_8_129t4
private theorem n13072_7_64j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨25657037,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_128j4 n13072_8_129j4
private theorem n13072_8_130j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25657037,26214400,by decide,by decide⟩ : ℚ) (⟨5542017317,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_130v (by simp) n13072_8_130t4
private theorem n13072_8_131j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5542017317,5662310400,by decide,by decide⟩ : ℚ) (⟨17319107,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_131v (by simp) n13072_8_131t4
private theorem n13072_7_65j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25657037,26214400,by decide,by decide⟩ : ℚ) (⟨17319107,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_130j4 n13072_8_131j4
private theorem n13072_6_32j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨17319107,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_64j4 n13072_7_65j4
private theorem n13072_8_132j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17319107,17694720,by decide,by decide⟩ : ℚ) (⟨41053413,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_132v (by simp) n13072_8_132t4
private theorem n13072_8_133j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41053413,41943040,by decide,by decide⟩ : ℚ) (⟨692788357,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_133v (by simp) n13072_8_133t4
private theorem n13072_7_66j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17319107,17694720,by decide,by decide⟩ : ℚ) (⟨692788357,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_132j4 n13072_8_133j4
private theorem n13072_7_67j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692788357,707788800,by decide,by decide⟩ : ℚ) (⟨400933,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_67v (by simp) n13072_7_67t4
private theorem n13072_6_33j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17319107,17694720,by decide,by decide⟩ : ℚ) (⟨400933,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_66j4 n13072_7_67j4
private theorem n13072_5_16j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨400933,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_32j4 n13072_6_33j4
private theorem n13072_7_68j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400933,409600,by decide,by decide⟩ : ℚ) (⟨27713435,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_68v (by simp) n13072_7_68t4
private theorem n13072_7_69j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨27713435,28311552,by decide,by decide⟩ : ℚ) (⟨86607413,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_69v (by simp) n13072_7_69t4
private theorem n13072_6_34j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400933,409600,by decide,by decide⟩ : ℚ) (⟨86607413,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_68j4 n13072_7_69j4
private theorem n13072_7_70j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86607413,88473600,by decide,by decide⟩ : ℚ) (⟨5132463,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_70v (by simp) n13072_7_70t4
private theorem n13072_7_71j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5132463,5242880,by decide,by decide⟩ : ℚ) (⟨1353331,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_71v (by simp) n13072_7_71t4
private theorem n13072_6_35j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86607413,88473600,by decide,by decide⟩ : ℚ) (⟨1353331,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_70j4 n13072_7_71j4
private theorem n13072_5_17j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨400933,409600,by decide,by decide⟩ : ℚ) (⟨1353331,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_34j4 n13072_6_35j4
private theorem n13072_4_8j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨1353331,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_16j4 n13072_5_17j4
private theorem n13072_7_72j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353331,1382400,by decide,by decide⟩ : ℚ) (⟨692928199,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_72v (by simp) n13072_7_72t4
private theorem n13072_7_73j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692928199,707788800,by decide,by decide⟩ : ℚ) (⟨641621,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_73v (by simp) n13072_7_73t4
private theorem n13072_6_36j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353331,1382400,by decide,by decide⟩ : ℚ) (⟨641621,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_72j4 n13072_7_73j4
private theorem n13072_7_74j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨641621,655360,by decide,by decide⟩ : ℚ) (⟨692972909,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_74v (by simp) n13072_7_74t4
private theorem n13072_7_75j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨692972909,707788800,by decide,by decide⟩ : ℚ) (⟨2165609,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_75v (by simp) n13072_7_75t4
private theorem n13072_6_37j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨641621,655360,by decide,by decide⟩ : ℚ) (⟨2165609,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_74j4 n13072_7_75j4
private theorem n13072_5_18j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353331,1382400,by decide,by decide⟩ : ℚ) (⟨2165609,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_36j4 n13072_6_37j4
private theorem n13072_7_76j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2165609,2211840,by decide,by decide⟩ : ℚ) (⟨25667281,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_76v (by simp) n13072_7_76t4
private theorem n13072_7_77j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25667281,26214400,by decide,by decide⟩ : ℚ) (⟨86629753,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_77v (by simp) n13072_7_77t4
private theorem n13072_6_38j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2165609,2211840,by decide,by decide⟩ : ℚ) (⟨86629753,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_76j4 n13072_7_77j4
private theorem n13072_7_78j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86629753,88473600,by decide,by decide⟩ : ℚ) (⟨138611837,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_78v (by simp) n13072_7_78t4
private theorem n13072_7_79j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138611837,141557760,by decide,by decide⟩ : ℚ) (⟨6267,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_79v (by simp) n13072_7_79t4
private theorem n13072_6_39j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86629753,88473600,by decide,by decide⟩ : ℚ) (⟨6267,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_78j4 n13072_7_79j4
private theorem n13072_5_19j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2165609,2211840,by decide,by decide⟩ : ℚ) (⟨6267,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_38j4 n13072_6_39j4
private theorem n13072_4_9j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353331,1382400,by decide,by decide⟩ : ℚ) (⟨6267,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_18j4 n13072_5_19j4
private theorem n13072_3_4j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨6267,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_8j4 n13072_4_9j4
private theorem n13072_7_80j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨6267,6400,by decide,by decide⟩ : ℚ) (⟨138620131,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_80v (by simp) n13072_7_80t4
private theorem n13072_7_81j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138620131,141557760,by decide,by decide⟩ : ℚ) (⟨86640119,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_81v (by simp) n13072_7_81t4
private theorem n13072_6_40j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨6267,6400,by decide,by decide⟩ : ℚ) (⟨86640119,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_80j4 n13072_7_81j4
private theorem n13072_7_82j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86640119,88473600,by decide,by decide⟩ : ℚ) (⟨25671887,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_82v (by simp) n13072_7_82t4
private theorem n13072_7_83j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25671887,26214400,by decide,by decide⟩ : ℚ) (⟨2166127,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_83v (by simp) n13072_7_83t4
private theorem n13072_6_41j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86640119,88473600,by decide,by decide⟩ : ℚ) (⟨2166127,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_82j4 n13072_7_83j4
private theorem n13072_5_20j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨6267,6400,by decide,by decide⟩ : ℚ) (⟨2166127,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_40j4 n13072_6_41j4
private theorem n13072_7_84j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2166127,2211840,by decide,by decide⟩ : ℚ) (⟨693180019,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_84v (by simp) n13072_7_84t4
private theorem n13072_7_85j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693180019,707788800,by decide,by decide⟩ : ℚ) (⟨641851,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_85v (by simp) n13072_7_85t4
private theorem n13072_6_42j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2166127,2211840,by decide,by decide⟩ : ℚ) (⟨641851,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_84j4 n13072_7_85j4
private theorem n13072_7_86j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨641851,655360,by decide,by decide⟩ : ℚ) (⟨693217817,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_86v (by simp) n13072_7_86t4
private theorem n13072_7_87j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693217817,707788800,by decide,by decide⟩ : ℚ) (⟨1353977,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_87v (by simp) n13072_7_87t4
private theorem n13072_6_43j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨641851,655360,by decide,by decide⟩ : ℚ) (⟨1353977,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_86j4 n13072_7_87j4
private theorem n13072_5_21j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2166127,2211840,by decide,by decide⟩ : ℚ) (⟨1353977,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_42j4 n13072_6_43j4
private theorem n13072_4_10j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨6267,6400,by decide,by decide⟩ : ℚ) (⟨1353977,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_20j4 n13072_5_21j4
private theorem n13072_7_88j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353977,1382400,by decide,by decide⟩ : ℚ) (⟨5135217,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_88v (by simp) n13072_7_88t4
private theorem n13072_7_89j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5135217,5242880,by decide,by decide⟩ : ℚ) (⟨86659003,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_89v (by simp) n13072_7_89t4
private theorem n13072_6_44j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353977,1382400,by decide,by decide⟩ : ℚ) (⟨86659003,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_88j4 n13072_7_89j4
private theorem n13072_7_90j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86659003,88473600,by decide,by decide⟩ : ℚ) (⟨138657881,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_90v (by simp) n13072_7_90t4
private theorem n13072_7_91j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138657881,141557760,by decide,by decide⟩ : ℚ) (⟨401219,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_91v (by simp) n13072_7_91t4
private theorem n13072_6_45j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86659003,88473600,by decide,by decide⟩ : ℚ) (⟨401219,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_90j4 n13072_7_91j4
private theorem n13072_5_22j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353977,1382400,by decide,by decide⟩ : ℚ) (⟨401219,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_44j4 n13072_6_45j4
private theorem n13072_7_92j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨401219,409600,by decide,by decide⟩ : ℚ) (⟨693323099,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_92v (by simp) n13072_7_92t4
private theorem n13072_7_93j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693323099,707788800,by decide,by decide⟩ : ℚ) (⟨3466697,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_93v (by simp) n13072_7_93t4
private theorem n13072_6_46j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨401219,409600,by decide,by decide⟩ : ℚ) (⟨3466697,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_92j4 n13072_7_93j4
private theorem n13072_7_94j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3466697,3538944,by decide,by decide⟩ : ℚ) (⟨25679827,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_94v (by simp) n13072_7_94t4
private theorem n13072_7_95j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25679827,26214400,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_95v (by simp) n13072_7_95t4
private theorem n13072_6_47j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3466697,3538944,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_94j4 n13072_7_95j4
private theorem n13072_5_23j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨401219,409600,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_46j4 n13072_6_47j4
private theorem n13072_4_11j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1353977,1382400,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_22j4 n13072_5_23j4
private theorem n13072_3_5j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨6267,6400,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_10j4 n13072_4_11j4
private theorem n13072_2_2j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨529,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_3_4j4 n13072_3_5j4
private theorem n13072_3_6j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_3_6v (by simp) n13072_3_6t5
private theorem n13072_7_96j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨693386047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_96v (by simp) n13072_7_96t4
private theorem n13072_7_97j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693386047,707788800,by decide,by decide⟩ : ℚ) (⟨3210189,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_97v (by simp) n13072_7_97t4
private theorem n13072_6_48j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨3210189,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_96j4 n13072_7_97j4
private theorem n13072_7_98j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3210189,3276800,by decide,by decide⟩ : ℚ) (⟨138683041,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_98v (by simp) n13072_7_98t4
private theorem n13072_7_99j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138683041,141557760,by decide,by decide⟩ : ℚ) (⟨10834831,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_99v (by simp) n13072_7_99t4
private theorem n13072_6_49j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3210189,3276800,by decide,by decide⟩ : ℚ) (⟨10834831,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_98j4 n13072_7_99j4
private theorem n13072_5_24j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨10834831,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_48j4 n13072_6_49j4
private theorem n13072_7_100j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10834831,11059200,by decide,by decide⟩ : ℚ) (⟨5136613,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_100v (by simp) n13072_7_100t4
private theorem n13072_7_101j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5136613,5242880,by decide,by decide⟩ : ℚ) (⟨86681989,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_101v (by simp) n13072_7_101t4
private theorem n13072_6_50j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10834831,11059200,by decide,by decide⟩ : ℚ) (⟨86681989,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_100j4 n13072_7_101j4
private theorem n13072_8_204j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86681989,88473600,by decide,by decide⟩ : ℚ) (⟨205470321,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_204v (by simp) n13072_8_204t4
private theorem n13072_8_205j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205470321,209715200,by decide,by decide⟩ : ℚ) (⟨693468649,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_205v (by simp) n13072_8_205t4
private theorem n13072_7_102j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86681989,88473600,by decide,by decide⟩ : ℚ) (⟨693468649,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_204j4 n13072_8_205j4
private theorem n13072_8_206j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693468649,707788800,by decide,by decide⟩ : ℚ) (⟨1109559773,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_206v (by simp) n13072_8_206t4
private theorem n13072_8_207j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109559773,1132462080,by decide,by decide⟩ : ℚ) (⟨10033,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_207v (by simp) n13072_8_207t4
private theorem n13072_7_103j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693468649,707788800,by decide,by decide⟩ : ℚ) (⟨10033,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_206j4 n13072_8_207j4
private theorem n13072_6_51j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86681989,88473600,by decide,by decide⟩ : ℚ) (⟨10033,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_102j4 n13072_7_103j4
private theorem n13072_5_25j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10834831,11059200,by decide,by decide⟩ : ℚ) (⟨10033,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_50j4 n13072_6_51j4
private theorem n13072_4_12j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨10033,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_24j4 n13072_5_25j4
private theorem n13072_8_208j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10033,10240,by decide,by decide⟩ : ℚ) (⟨5547895631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_208v (by simp) n13072_8_208t4
private theorem n13072_8_209j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5547895631,5662310400,by decide,by decide⟩ : ℚ) (⟨693492839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_209v (by simp) n13072_8_209t4
private theorem n13072_7_104j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10033,10240,by decide,by decide⟩ : ℚ) (⟨693492839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_208j4 n13072_8_209j4
private theorem n13072_8_210j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693492839,707788800,by decide,by decide⟩ : ℚ) (⟨205481071,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_210v (by simp) n13072_8_210t4
private theorem n13072_8_211j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205481071,209715200,by decide,by decide⟩ : ℚ) (⟨17337607,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_211v (by simp) n13072_8_211t4
private theorem n13072_7_105j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693492839,707788800,by decide,by decide⟩ : ℚ) (⟨17337607,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_210j4 n13072_8_211j4
private theorem n13072_6_52j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10033,10240,by decide,by decide⟩ : ℚ) (⟨17337607,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_104j4 n13072_7_105j4
private theorem n13072_8_212j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17337607,17694720,by decide,by decide⟩ : ℚ) (⟨221923147,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_212v (by simp) n13072_8_212t4
private theorem n13072_8_213j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨221923147,226492416,by decide,by decide⟩ : ℚ) (⟨25685751,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_213v (by simp) n13072_8_213t4
private theorem n13072_7_106j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17337607,17694720,by decide,by decide⟩ : ℚ) (⟨25685751,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_212j4 n13072_8_213j4
private theorem n13072_8_214j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25685751,26214400,by decide,by decide⟩ : ℚ) (⟨5548164857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_214v (by simp) n13072_8_214t4
private theorem n13072_8_215j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548164857,5662310400,by decide,by decide⟩ : ℚ) (⟨10836341,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_215v (by simp) n13072_8_215t4
private theorem n13072_7_107j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25685751,26214400,by decide,by decide⟩ : ℚ) (⟨10836341,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_214j4 n13072_8_215j4
private theorem n13072_6_53j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17337607,17694720,by decide,by decide⟩ : ℚ) (⟨10836341,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_106j4 n13072_7_107j4
private theorem n13072_5_26j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10033,10240,by decide,by decide⟩ : ℚ) (⟨10836341,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_52j4 n13072_6_53j4
private theorem n13072_8_216j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10836341,11059200,by decide,by decide⟩ : ℚ) (⟨41098129,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_216v (by simp) n13072_8_216t4
private theorem n13072_8_217j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41098129,41943040,by decide,by decide⟩ : ℚ) (⟨138707183,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_217v (by simp) n13072_8_217t4
private theorem n13072_7_108j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10836341,11059200,by decide,by decide⟩ : ℚ) (⟨138707183,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_216j4 n13072_8_217j4
private theorem n13072_8_218j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138707183,141557760,by decide,by decide⟩ : ℚ) (⟨5548326301,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_218v (by simp) n13072_8_218t4
private theorem n13072_8_219j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548326301,5662310400,by decide,by decide⟩ : ℚ) (⟨3210859,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_219v (by simp) n13072_8_219t4
private theorem n13072_7_109j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138707183,141557760,by decide,by decide⟩ : ℚ) (⟨3210859,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_218j4 n13072_8_219j4
private theorem n13072_6_54j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10836341,11059200,by decide,by decide⟩ : ℚ) (⟨3210859,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_108j4 n13072_7_109j4
private theorem n13072_8_220j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3210859,3276800,by decide,by decide⟩ : ℚ) (⟨5548401467,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_220v (by simp) n13072_8_220t4
private theorem n13072_8_221j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548401467,5662310400,by decide,by decide⟩ : ℚ) (⟨138710941,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_221v (by simp) n13072_8_221t4
private theorem n13072_7_110j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3210859,3276800,by decide,by decide⟩ : ℚ) (⟨138710941,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_220j4 n13072_8_221j4
private theorem n13072_8_222j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138710941,141557760,by decide,by decide⟩ : ℚ) (⟨41099799,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_222v (by simp) n13072_8_222t4
private theorem n13072_8_223j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41099799,41943040,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_223v (by simp) n13072_8_223t4
private theorem n13072_7_111j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138710941,141557760,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_222j4 n13072_8_223j4
private theorem n13072_6_55j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3210859,3276800,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_110j4 n13072_7_111j4
private theorem n13072_5_27j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10836341,11059200,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_54j4 n13072_6_55j4
private theorem n13072_4_13j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨10033,10240,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_26j4 n13072_5_27j4
private theorem n13072_3_6j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨169327,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_12j4 n13072_4_13j4
private theorem n13072_3_7j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_3_7v (by simp) n13072_3_7t5
private theorem n13072_8_224j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨5548540447,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_224v (by simp) n13072_8_224t4
private theorem n13072_8_225j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548540447,5662310400,by decide,by decide⟩ : ℚ) (⟨25687837,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_225v (by simp) n13072_8_225t4
private theorem n13072_7_112j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨25687837,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_224j4 n13072_8_225j4
private theorem n13072_8_226j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25687837,26214400,by decide,by decide⟩ : ℚ) (⟨1109720833,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_226v (by simp) n13072_8_226t4
private theorem n13072_8_227j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109720833,1132462080,by decide,by decide⟩ : ℚ) (⟨17339483,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_227v (by simp) n13072_8_227t4
private theorem n13072_7_113j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25687837,26214400,by decide,by decide⟩ : ℚ) (⟨17339483,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_226j4 n13072_8_227j4
private theorem n13072_6_56j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨17339483,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_112j4 n13072_7_113j4
private theorem n13072_8_228j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17339483,17694720,by decide,by decide⟩ : ℚ) (⟨205506073,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_228v (by simp) n13072_8_228t4
private theorem n13072_8_229j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205506073,209715200,by decide,by decide⟩ : ℚ) (⟨693586549,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_229v (by simp) n13072_8_229t4
private theorem n13072_7_114j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17339483,17694720,by decide,by decide⟩ : ℚ) (⟨693586549,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_228j4 n13072_8_229j4
private theorem n13072_8_230j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693586549,707788800,by decide,by decide⟩ : ℚ) (⟨5548719817,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_230v (by simp) n13072_8_230t4
private theorem n13072_8_231j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548719817,5662310400,by decide,by decide⟩ : ℚ) (⟨80277,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_231v (by simp) n13072_8_231t4
private theorem n13072_7_115j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693586549,707788800,by decide,by decide⟩ : ℚ) (⟨80277,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_230j4 n13072_8_231j4
private theorem n13072_6_57j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17339483,17694720,by decide,by decide⟩ : ℚ) (⟨80277,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_114j4 n13072_7_115j4
private theorem n13072_5_28j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨80277,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_56j4 n13072_6_57j4
private theorem n13072_8_232j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨80277,81920,by decide,by decide⟩ : ℚ) (⟨1109754331,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_232v (by simp) n13072_8_232t4
private theorem n13072_9_466j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109754331,1132462080,by decide,by decide⟩ : ℚ) (⟨1644084143,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_466v (by simp) n13072_9_466t4
private theorem n13072_9_467j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1644084143,1677721600,by decide,by decide⟩ : ℚ) (⟨693599507,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_467v (by simp) n13072_9_467t4
private theorem n13072_8_233j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109754331,1132462080,by decide,by decide⟩ : ℚ) (⟨693599507,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_466j4 n13072_9_467j4
private theorem n13072_7_116j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨80277,81920,by decide,by decide⟩ : ℚ) (⟨693599507,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_232j4 n13072_8_233j4
private theorem n13072_9_468j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693599507,707788800,by decide,by decide⟩ : ℚ) (⟨8878092599,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_468v (by simp) n13072_9_468t4
private theorem n13072_9_469j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8878092599,9059696640,by decide,by decide⟩ : ℚ) (⟨205511831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_469v (by simp) n13072_9_469t4
private theorem n13072_8_234j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693599507,707788800,by decide,by decide⟩ : ℚ) (⟨205511831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_468j4 n13072_9_469j4
private theorem n13072_9_470j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205511831,209715200,by decide,by decide⟩ : ℚ) (⟨8878129189,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_470v (by simp) n13072_9_470t4
private theorem n13072_9_471j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8878129189,9059696640,by decide,by decide⟩ : ℚ) (⟨86700653,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_471v (by simp) n13072_9_471t4
private theorem n13072_8_235j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205511831,209715200,by decide,by decide⟩ : ℚ) (⟨86700653,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_470j4 n13072_9_471j4
private theorem n13072_7_117j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693599507,707788800,by decide,by decide⟩ : ℚ) (⟨86700653,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_234j4 n13072_8_235j4
private theorem n13072_6_58j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨80277,81920,by decide,by decide⟩ : ℚ) (⟨86700653,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_116j4 n13072_7_117j4
private theorem n13072_9_472j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86700653,88473600,by decide,by decide⟩ : ℚ) (⟨1644104469,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_472v (by simp) n13072_9_472t4
private theorem n13072_9_473j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1644104469,1677721600,by decide,by decide⟩ : ℚ) (⟨1109772623,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_473v (by simp) n13072_9_473t4
private theorem n13072_8_236j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86700653,88473600,by decide,by decide⟩ : ℚ) (⟨1109772623,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_472j4 n13072_9_473j4
private theorem n13072_9_474j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109772623,1132462080,by decide,by decide⟩ : ℚ) (⟨44390987101,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_474v (by simp) n13072_9_474t4
private theorem n13072_9_475j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44390987101,45298483200,by decide,by decide⟩ : ℚ) (⟨1027571,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_475v (by simp) n13072_9_475t4
private theorem n13072_8_237j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109772623,1132462080,by decide,by decide⟩ : ℚ) (⟨1027571,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_474j4 n13072_9_475j4
private theorem n13072_7_118j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86700653,88473600,by decide,by decide⟩ : ℚ) (⟨1027571,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_236j4 n13072_8_237j4
private theorem n13072_9_476j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1027571,1048576,by decide,by decide⟩ : ℚ) (⟨44391145211,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_476v (by simp) n13072_9_476t4
private theorem n13072_9_477j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44391145211,45298483200,by decide,by decide⟩ : ℚ) (⟨5548902641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_477v (by simp) n13072_9_477t4
private theorem n13072_8_238j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1027571,1048576,by decide,by decide⟩ : ℚ) (⟨5548902641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_476j4 n13072_9_477j4
private theorem n13072_9_478j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548902641,5662310400,by decide,by decide⟩ : ℚ) (⟨328824407,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_478v (by simp) n13072_9_478t4
private theorem n13072_9_479j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328824407,335544320,by decide,by decide⟩ : ℚ) (⟨1354717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_479v (by simp) n13072_9_479t4
private theorem n13072_8_239j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548902641,5662310400,by decide,by decide⟩ : ℚ) (⟨1354717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_478j4 n13072_9_479j4
private theorem n13072_7_119j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1027571,1048576,by decide,by decide⟩ : ℚ) (⟨1354717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_238j4 n13072_8_239j4
private theorem n13072_6_59j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨86700653,88473600,by decide,by decide⟩ : ℚ) (⟨1354717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_118j4 n13072_7_119j4
private theorem n13072_5_29j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨80277,81920,by decide,by decide⟩ : ℚ) (⟨1354717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_58j4 n13072_6_59j4
private theorem n13072_4_14j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨1354717,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_28j4 n13072_5_29j4
private theorem n13072_9_480j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1354717,1382400,by decide,by decide⟩ : ℚ) (⟨8878287251,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_480v (by simp) n13072_9_480t4
private theorem n13072_9_481j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8878287251,9059696640,by decide,by decide⟩ : ℚ) (⟨205516221,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_481v (by simp) n13072_9_481t4
private theorem n13072_8_240j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1354717,1382400,by decide,by decide⟩ : ℚ) (⟨205516221,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_480j4 n13072_9_481j4
private theorem n13072_9_482j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205516221,209715200,by decide,by decide⟩ : ℚ) (⟨44391569093,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_482v (by simp) n13072_9_482t4
private theorem n13072_9_483j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44391569093,45298483200,by decide,by decide⟩ : ℚ) (⟨138723851,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_483v (by simp) n13072_9_483t4
private theorem n13072_8_241j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨205516221,209715200,by decide,by decide⟩ : ℚ) (⟨138723851,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_482j4 n13072_9_483j4
private theorem n13072_7_120j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1354717,1382400,by decide,by decide⟩ : ℚ) (⟨138723851,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_240j4 n13072_8_241j4
private theorem n13072_9_484j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138723851,141557760,by decide,by decide⟩ : ℚ) (⟨1644136793,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_484v (by simp) n13072_9_484t4
private theorem n13072_9_485j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1644136793,1677721600,by decide,by decide⟩ : ℚ) (⟨1109793809,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_485v (by simp) n13072_9_485t4
private theorem n13072_8_242j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138723851,141557760,by decide,by decide⟩ : ℚ) (⟨1109793809,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_484j4 n13072_9_485j4
private theorem n13072_9_486j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109793809,1132462080,by decide,by decide⟩ : ℚ) (⟨44391809161,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_486v (by simp) n13072_9_486t4
private theorem n13072_9_487j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44391809161,45298483200,by decide,by decide⟩ : ℚ) (⟨3211217,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_487v (by simp) n13072_9_487t4
private theorem n13072_8_243j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1109793809,1132462080,by decide,by decide⟩ : ℚ) (⟨3211217,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_486j4 n13072_9_487j4
private theorem n13072_7_121j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨138723851,141557760,by decide,by decide⟩ : ℚ) (⟨3211217,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_242j4 n13072_8_243j4
private theorem n13072_6_60j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1354717,1382400,by decide,by decide⟩ : ℚ) (⟨3211217,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_120j4 n13072_7_121j4
private theorem n13072_9_488j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3211217,3276800,by decide,by decide⟩ : ℚ) (⟨8878383259,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_488v (by simp) n13072_9_488t4
private theorem n13072_9_489j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8878383259,9059696640,by decide,by decide⟩ : ℚ) (⟨5548995827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_489v (by simp) n13072_9_489t4
private theorem n13072_8_244j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3211217,3276800,by decide,by decide⟩ : ℚ) (⟨5548995827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_488j4 n13072_9_489j4
private theorem n13072_9_490j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548995827,5662310400,by decide,by decide⟩ : ℚ) (⟨328829739,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_490v (by simp) n13072_9_490t4
private theorem n13072_9_491j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨328829739,335544320,by decide,by decide⟩ : ℚ) (⟨693625949,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_491v (by simp) n13072_9_491t4
private theorem n13072_8_245j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5548995827,5662310400,by decide,by decide⟩ : ℚ) (⟨693625949,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_490j4 n13072_9_491j4
private theorem n13072_7_122j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3211217,3276800,by decide,by decide⟩ : ℚ) (⟨693625949,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_244j4 n13072_8_245j4
private theorem n13072_9_492j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693625949,707788800,by decide,by decide⟩ : ℚ) (⟨44392104523,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_492v (by simp) n13072_9_492t4
private theorem n13072_9_493j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44392104523,45298483200,by decide,by decide⟩ : ℚ) (⟨41103839,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_493v (by simp) n13072_9_493t4
private theorem n13072_8_246j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693625949,707788800,by decide,by decide⟩ : ℚ) (⟨41103839,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_492j4 n13072_9_493j4
private theorem n13072_9_494j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41103839,41943040,by decide,by decide⟩ : ℚ) (⟨44392185521,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_494v (by simp) n13072_9_494t4
private theorem n13072_9_495j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44392185521,45298483200,by decide,by decide⟩ : ℚ) (⟨2167589,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_495v (by simp) n13072_9_495t4
private theorem n13072_8_247j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41103839,41943040,by decide,by decide⟩ : ℚ) (⟨2167589,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_494j4 n13072_9_495j4
private theorem n13072_7_123j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693625949,707788800,by decide,by decide⟩ : ℚ) (⟨2167589,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_246j4 n13072_8_247j4
private theorem n13072_6_61j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨3211217,3276800,by decide,by decide⟩ : ℚ) (⟨2167589,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_122j4 n13072_7_123j4
private theorem n13072_5_30j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1354717,1382400,by decide,by decide⟩ : ℚ) (⟨2167589,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_60j4 n13072_6_61j4
private theorem n13072_9_496j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2167589,2211840,by decide,by decide⟩ : ℚ) (⟨1644157693,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_496v (by simp) n13072_9_496t4
private theorem n13072_9_497j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1644157693,1677721600,by decide,by decide⟩ : ℚ) (⟨5549036311,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_497v (by simp) n13072_9_497t4
private theorem n13072_8_248j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2167589,2211840,by decide,by decide⟩ : ℚ) (⟨5549036311,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_496j4 n13072_9_497j4
private theorem n13072_9_498j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5549036311,5662310400,by decide,by decide⟩ : ℚ) (⟨8878464209,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_498v (by simp) n13072_9_498t4
private theorem n13072_9_499j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨8878464209,9059696640,by decide,by decide⟩ : ℚ) (⟨25690017,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_499v (by simp) n13072_9_499t4
private theorem n13072_8_249j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5549036311,5662310400,by decide,by decide⟩ : ℚ) (⟨25690017,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_498j4 n13072_9_499j4
private theorem n13072_7_124j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2167589,2211840,by decide,by decide⟩ : ℚ) (⟨25690017,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_248j4 n13072_8_249j4
private theorem n13072_9_500j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25690017,26214400,by decide,by decide⟩ : ℚ) (⟨1775695019,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_500v (by simp) n13072_9_500t4
private theorem n13072_9_501j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1775695019,1811939328,by decide,by decide⟩ : ℚ) (⟨5549049917,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_501v (by simp) n13072_9_501t4
private theorem n13072_8_250j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25690017,26214400,by decide,by decide⟩ : ℚ) (⟨5549049917,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_500j4 n13072_9_501j4
private theorem n13072_9_502j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5549049917,5662310400,by decide,by decide⟩ : ℚ) (⟨1644163739,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_502v (by simp) n13072_9_502t4
private theorem n13072_9_503j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1644163739,1677721600,by decide,by decide⟩ : ℚ) (⟨17340797,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_503v (by simp) n13072_9_503t4
private theorem n13072_8_251j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨5549049917,5662310400,by decide,by decide⟩ : ℚ) (⟨17340797,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_502j4 n13072_9_503j4
private theorem n13072_7_125j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨25690017,26214400,by decide,by decide⟩ : ℚ) (⟨17340797,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_250j4 n13072_8_251j4
private theorem n13072_6_62j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2167589,2211840,by decide,by decide⟩ : ℚ) (⟨17340797,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_124j4 n13072_7_125j4
private theorem n13072_9_504j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17340797,17694720,by decide,by decide⟩ : ℚ) (⟨44392457431,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_504v (by simp) n13072_9_504t4
private theorem n13072_9_505j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨44392457431,45298483200,by decide,by decide⟩ : ℚ) (⟨41104141,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_9_505v (by simp) n13072_9_505t4
private theorem n13072_8_252j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17340797,17694720,by decide,by decide⟩ : ℚ) (⟨41104141,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_9_504j4 n13072_9_505j4
private theorem n13072_8_253j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨41104141,41943040,by decide,by decide⟩ : ℚ) (⟨693632737,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_8_253v (by simp) n13072_8_253t4
private theorem n13072_7_126j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17340797,17694720,by decide,by decide⟩ : ℚ) (⟨693632737,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_8_252j4 n13072_8_253j4
private theorem n13072_7_127j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨693632737,707788800,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13072_7_127v (by simp) n13072_7_127t4
private theorem n13072_6_63j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨17340797,17694720,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_7_126j4 n13072_7_127j4
private theorem n13072_5_31j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨2167589,2211840,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_6_62j4 n13072_6_63j4
private theorem n13072_4_15j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1354717,1382400,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_5_30j4 n13072_5_31j4
private theorem n13072_3_7j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨169327,172800,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_4_14j4 n13072_4_15j4
private theorem n13072_2_3j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_3_6j4 n13072_3_7j4
private theorem n13072_2_3j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨529,540,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13072_3_6j5 n13072_3_7j5
private theorem n13072_1_1j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_2_2j4 n13072_2_3j4
private theorem n13072_1_1j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨1057,1080,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13072_2_2j5 n13072_2_3j5
private theorem n13072_0_0j4 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13072_1_0j4 n13072_1_1j4
private theorem n13072_0_0j5 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13072_1_0j5 n13072_1_1j5
private theorem n13072_0_0j10 : SpanFeatureComponent (atomOwner ⟨13072,by decide⟩) 195 (⟨659,675,by decide,by decide⟩ : ℚ) (⟨49,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion363.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13072_valid endpointValue13073_valid endpointPass13072_10
theorem atomReplay13072 : Numerics.SpanFeatureBounds (atomOwner ⟨13072,by decide⟩) (atomSpan ⟨13072,by decide⟩) (atomLeft ⟨13072,by decide⟩) (atomRight ⟨13072,by decide⟩) := by
  have hs : atomSpan ⟨13072,by decide⟩ = 195 := by decide +kernel
  have hl : atomLeft ⟨13072,by decide⟩ = (⟨659,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13072,by decide⟩ = (⟨49,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13072_0_0j0
  · exact n13072_0_0j1
  · exact n13072_0_0j2
  · exact n13072_0_0j3
  · exact n13072_0_0j4
  · exact n13072_0_0j5
  · exact n13072_0_0j6
  · exact n13072_0_0j7
  · exact n13072_0_0j8
  · exact n13072_0_0j9
  · exact n13072_0_0j10
private theorem n13073_0_0j0 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t0
private theorem n13073_0_0j1 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t1
private theorem n13073_0_0j2 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t2
private theorem n13073_0_0j3 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t3
private theorem n13073_0_0j6 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes196) n13073_0_0v (fun _ => activeSpan196) n13073_0_0t6
private theorem n13073_0_0j7 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t7
private theorem n13073_0_0j8 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t8
private theorem n13073_0_0j9 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_0_0v (by simp) n13073_0_0t9
private theorem n13073_1_0j5 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨2647,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_1_0v (by simp) n13073_1_0t5
private theorem n13073_2_2j5 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨2647,2700,by decide,by decide⟩ : ℚ) (⟨6277,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_2_2v (by simp) n13073_2_2t5
private theorem n13073_2_3j5 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨6277,6400,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13073_2_3v (by simp) n13073_2_3t5
private theorem n13073_1_1j5 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨2647,2700,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13073_2_2j5 n13073_2_3j5
private theorem n13073_0_0j5 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13073_1_0j5 n13073_1_1j5
private theorem n13073_0_0j4 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion211.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13073_valid endpointValue13074_valid endpointPass13073_4
private theorem n13073_0_0j10 : SpanFeatureComponent (atomOwner ⟨13073,by decide⟩) 196 (⟨49,50,by decide,by decide⟩ : ℚ) (⟨5299,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion364.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13073_valid endpointValue13074_valid endpointPass13073_10
theorem atomReplay13073 : Numerics.SpanFeatureBounds (atomOwner ⟨13073,by decide⟩) (atomSpan ⟨13073,by decide⟩) (atomLeft ⟨13073,by decide⟩) (atomRight ⟨13073,by decide⟩) := by
  have hs : atomSpan ⟨13073,by decide⟩ = 196 := by decide +kernel
  have hl : atomLeft ⟨13073,by decide⟩ = (⟨49,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13073,by decide⟩ = (⟨5299,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13073_0_0j0
  · exact n13073_0_0j1
  · exact n13073_0_0j2
  · exact n13073_0_0j3
  · exact n13073_0_0j4
  · exact n13073_0_0j5
  · exact n13073_0_0j6
  · exact n13073_0_0j7
  · exact n13073_0_0j8
  · exact n13073_0_0j9
  · exact n13073_0_0j10
private theorem n13074_0_0j0 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t0
private theorem n13074_0_0j1 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t1
private theorem n13074_0_0j2 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t2
private theorem n13074_0_0j3 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t3
private theorem n13074_0_0j6 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes196) n13074_0_0v (fun _ => activeSpan196) n13074_0_0t6
private theorem n13074_0_0j7 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t7
private theorem n13074_0_0j8 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t8
private theorem n13074_0_0j9 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_0_0v (by simp) n13074_0_0t9
private theorem n13074_1_0j5 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨393,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_1_0v (by simp) n13074_1_0t5
private theorem n13074_2_2j5 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨393,400,by decide,by decide⟩ : ℚ) (⟨169883,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_2_2v (by simp) n13074_2_2t5
private theorem n13074_2_3j5 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨169883,172800,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13074_2_3v (by simp) n13074_2_3t5
private theorem n13074_1_1j5 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨393,400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13074_2_2j5 n13074_2_3j5
private theorem n13074_0_0j5 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13074_1_0j5 n13074_1_1j5
private theorem n13074_0_0j4 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion211.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13074_valid endpointValue13075_valid endpointPass13074_4
private theorem n13074_0_0j10 : SpanFeatureComponent (atomOwner ⟨13074,by decide⟩) 196 (⟨5299,5400,by decide,by decide⟩ : ℚ) (⟨664,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion364.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13074_valid endpointValue13075_valid endpointPass13074_10
theorem atomReplay13074 : Numerics.SpanFeatureBounds (atomOwner ⟨13074,by decide⟩) (atomSpan ⟨13074,by decide⟩) (atomLeft ⟨13074,by decide⟩) (atomRight ⟨13074,by decide⟩) := by
  have hs : atomSpan ⟨13074,by decide⟩ = 196 := by decide +kernel
  have hl : atomLeft ⟨13074,by decide⟩ = (⟨5299,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13074,by decide⟩ = (⟨664,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13074_0_0j0
  · exact n13074_0_0j1
  · exact n13074_0_0j2
  · exact n13074_0_0j3
  · exact n13074_0_0j4
  · exact n13074_0_0j5
  · exact n13074_0_0j6
  · exact n13074_0_0j7
  · exact n13074_0_0j8
  · exact n13074_0_0j9
  · exact n13074_0_0j10
private theorem n13075_0_0j0 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t0
private theorem n13075_0_0j1 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t1
private theorem n13075_0_0j2 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t2
private theorem n13075_0_0j3 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t3
private theorem n13075_0_0j6 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes196) n13075_0_0v (fun _ => activeSpan196) n13075_0_0t6
private theorem n13075_0_0j7 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t7
private theorem n13075_0_0j8 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t8
private theorem n13075_0_0j9 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_0_0v (by simp) n13075_0_0t9
private theorem n13075_1_0j5 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨5317,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_1_0v (by simp) n13075_1_0t5
private theorem n13075_2_2j5 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨5317,5400,by decide,by decide⟩ : ℚ) (⟨170191,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_2_2v (by simp) n13075_2_2t5
private theorem n13075_2_3j5 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨170191,172800,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13075_2_3v (by simp) n13075_2_3t5
private theorem n13075_1_1j5 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨5317,5400,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13075_2_2j5 n13075_2_3j5
private theorem n13075_0_0j5 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13075_1_0j5 n13075_1_1j5
private theorem n13075_0_0j4 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion211.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13075_valid endpointValue13076_valid endpointPass13075_4
private theorem n13075_0_0j10 : SpanFeatureComponent (atomOwner ⟨13075,by decide⟩) 196 (⟨664,675,by decide,by decide⟩ : ℚ) (⟨197,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion364.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13075_valid endpointValue13076_valid endpointPass13075_10
theorem atomReplay13075 : Numerics.SpanFeatureBounds (atomOwner ⟨13075,by decide⟩) (atomSpan ⟨13075,by decide⟩) (atomLeft ⟨13075,by decide⟩) (atomRight ⟨13075,by decide⟩) := by
  have hs : atomSpan ⟨13075,by decide⟩ = 196 := by decide +kernel
  have hl : atomLeft ⟨13075,by decide⟩ = (⟨664,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13075,by decide⟩ = (⟨197,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13075_0_0j0
  · exact n13075_0_0j1
  · exact n13075_0_0j2
  · exact n13075_0_0j3
  · exact n13075_0_0j4
  · exact n13075_0_0j5
  · exact n13075_0_0j6
  · exact n13075_0_0j7
  · exact n13075_0_0j8
  · exact n13075_0_0j9
  · exact n13075_0_0j10
private theorem n13076_0_0j0 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t0
private theorem n13076_0_0j1 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t1
private theorem n13076_0_0j2 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t2
private theorem n13076_0_0j3 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t3
private theorem n13076_0_0j6 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13076_0_0v (fun _ => activeSpan197) n13076_0_0t6
private theorem n13076_0_0j7 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t7
private theorem n13076_0_0j8 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t8
private theorem n13076_0_0j9 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_0_0v (by simp) n13076_0_0t9
private theorem n13076_1_0j5 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨5321,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_1_0v (by simp) n13076_1_0t5
private theorem n13076_2_2j5 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨5321,5400,by decide,by decide⟩ : ℚ) (⟨6309,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_2_2v (by simp) n13076_2_2t5
private theorem n13076_2_3j5 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨6309,6400,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13076_2_3v (by simp) n13076_2_3t5
private theorem n13076_1_1j5 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨5321,5400,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13076_2_2j5 n13076_2_3j5
private theorem n13076_0_0j5 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13076_1_0j5 n13076_1_1j5
private theorem n13076_0_0j4 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13076_valid endpointValue13077_valid endpointPass13076_4
private theorem n13076_0_0j10 : SpanFeatureComponent (atomOwner ⟨13076,by decide⟩) 197 (⟨197,200,by decide,by decide⟩ : ℚ) (⟨2663,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13076_valid endpointValue13077_valid endpointPass13076_10
theorem atomReplay13076 : Numerics.SpanFeatureBounds (atomOwner ⟨13076,by decide⟩) (atomSpan ⟨13076,by decide⟩) (atomLeft ⟨13076,by decide⟩) (atomRight ⟨13076,by decide⟩) := by
  have hs : atomSpan ⟨13076,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13076,by decide⟩ = (⟨197,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13076,by decide⟩ = (⟨2663,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13076_0_0j0
  · exact n13076_0_0j1
  · exact n13076_0_0j2
  · exact n13076_0_0j3
  · exact n13076_0_0j4
  · exact n13076_0_0j5
  · exact n13076_0_0j6
  · exact n13076_0_0j7
  · exact n13076_0_0j8
  · exact n13076_0_0j9
  · exact n13076_0_0j10
private theorem n13077_0_0j0 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t0
private theorem n13077_0_0j1 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t1
private theorem n13077_0_0j2 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t2
private theorem n13077_0_0j3 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t3
private theorem n13077_0_0j6 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13077_0_0v (fun _ => activeSpan197) n13077_0_0t6
private theorem n13077_0_0j7 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t7
private theorem n13077_0_0j8 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t8
private theorem n13077_0_0j9 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_0_0v (by simp) n13077_0_0t9
private theorem n13077_1_0j5 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨170533,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_1_0v (by simp) n13077_1_0t5
private theorem n13077_1_1j5 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨170533,172800,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13077_1_1v (by simp) n13077_1_1t5
private theorem n13077_0_0j5 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13077_1_0j5 n13077_1_1j5
private theorem n13077_0_0j4 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13077_valid endpointValue13078_valid endpointPass13077_4
private theorem n13077_0_0j10 : SpanFeatureComponent (atomOwner ⟨13077,by decide⟩) 197 (⟨2663,2700,by decide,by decide⟩ : ℚ) (⟨79,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13077_valid endpointValue13078_valid endpointPass13077_10
theorem atomReplay13077 : Numerics.SpanFeatureBounds (atomOwner ⟨13077,by decide⟩) (atomSpan ⟨13077,by decide⟩) (atomLeft ⟨13077,by decide⟩) (atomRight ⟨13077,by decide⟩) := by
  have hs : atomSpan ⟨13077,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13077,by decide⟩ = (⟨2663,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13077,by decide⟩ = (⟨79,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13077_0_0j0
  · exact n13077_0_0j1
  · exact n13077_0_0j2
  · exact n13077_0_0j3
  · exact n13077_0_0j4
  · exact n13077_0_0j5
  · exact n13077_0_0j6
  · exact n13077_0_0j7
  · exact n13077_0_0j8
  · exact n13077_0_0j9
  · exact n13077_0_0j10
private theorem n13078_0_0j0 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t0
private theorem n13078_0_0j1 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t1
private theorem n13078_0_0j2 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t2
private theorem n13078_0_0j3 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t3
private theorem n13078_0_0j5 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t5
private theorem n13078_0_0j6 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13078_0_0v (fun _ => activeSpan197) n13078_0_0t6
private theorem n13078_0_0j7 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t7
private theorem n13078_0_0j8 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t8
private theorem n13078_0_0j9 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13078_0_0v (by simp) n13078_0_0t9
private theorem n13078_0_0j4 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13078_valid endpointValue13079_valid endpointPass13078_4
private theorem n13078_0_0j10 : SpanFeatureComponent (atomOwner ⟨13078,by decide⟩) 197 (⟨79,80,by decide,by decide⟩ : ℚ) (⟨170747,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13078_valid endpointValue13079_valid endpointPass13078_10
theorem atomReplay13078 : Numerics.SpanFeatureBounds (atomOwner ⟨13078,by decide⟩) (atomSpan ⟨13078,by decide⟩) (atomLeft ⟨13078,by decide⟩) (atomRight ⟨13078,by decide⟩) := by
  have hs : atomSpan ⟨13078,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13078,by decide⟩ = (⟨79,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13078,by decide⟩ = (⟨170747,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13078_0_0j0
  · exact n13078_0_0j1
  · exact n13078_0_0j2
  · exact n13078_0_0j3
  · exact n13078_0_0j4
  · exact n13078_0_0j5
  · exact n13078_0_0j6
  · exact n13078_0_0j7
  · exact n13078_0_0j8
  · exact n13078_0_0j9
  · exact n13078_0_0j10
private theorem n13079_0_0j0 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t0
private theorem n13079_0_0j1 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t1
private theorem n13079_0_0j2 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t2
private theorem n13079_0_0j3 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t3
private theorem n13079_0_0j5 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t5
private theorem n13079_0_0j6 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13079_0_0v (fun _ => activeSpan197) n13079_0_0t6
private theorem n13079_0_0j7 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t7
private theorem n13079_0_0j8 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t8
private theorem n13079_0_0j9 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13079_0_0v (by simp) n13079_0_0t9
private theorem n13079_0_0j4 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13079_valid endpointValue13080_valid endpointPass13079_4
private theorem n13079_0_0j10 : SpanFeatureComponent (atomOwner ⟨13079,by decide⟩) 197 (⟨170747,172800,by decide,by decide⟩ : ℚ) (⟨5339,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13079_valid endpointValue13080_valid endpointPass13079_10
theorem atomReplay13079 : Numerics.SpanFeatureBounds (atomOwner ⟨13079,by decide⟩) (atomSpan ⟨13079,by decide⟩) (atomLeft ⟨13079,by decide⟩) (atomRight ⟨13079,by decide⟩) := by
  have hs : atomSpan ⟨13079,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13079,by decide⟩ = (⟨170747,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13079,by decide⟩ = (⟨5339,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13079_0_0j0
  · exact n13079_0_0j1
  · exact n13079_0_0j2
  · exact n13079_0_0j3
  · exact n13079_0_0j4
  · exact n13079_0_0j5
  · exact n13079_0_0j6
  · exact n13079_0_0j7
  · exact n13079_0_0j8
  · exact n13079_0_0j9
  · exact n13079_0_0j10
private theorem n13080_0_0j0 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t0
private theorem n13080_0_0j1 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t1
private theorem n13080_0_0j2 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t2
private theorem n13080_0_0j3 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t3
private theorem n13080_0_0j5 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t5
private theorem n13080_0_0j6 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13080_0_0v (fun _ => activeSpan197) n13080_0_0t6
private theorem n13080_0_0j7 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t7
private theorem n13080_0_0j8 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t8
private theorem n13080_0_0j9 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13080_0_0v (by simp) n13080_0_0t9
private theorem n13080_0_0j4 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13080_valid endpointValue13081_valid endpointPass13080_4
private theorem n13080_0_0j10 : SpanFeatureComponent (atomOwner ⟨13080,by decide⟩) 197 (⟨5339,5400,by decide,by decide⟩ : ℚ) (⟨6331,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13080_valid endpointValue13081_valid endpointPass13080_10
theorem atomReplay13080 : Numerics.SpanFeatureBounds (atomOwner ⟨13080,by decide⟩) (atomSpan ⟨13080,by decide⟩) (atomLeft ⟨13080,by decide⟩) (atomRight ⟨13080,by decide⟩) := by
  have hs : atomSpan ⟨13080,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13080,by decide⟩ = (⟨5339,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13080,by decide⟩ = (⟨6331,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13080_0_0j0
  · exact n13080_0_0j1
  · exact n13080_0_0j2
  · exact n13080_0_0j3
  · exact n13080_0_0j4
  · exact n13080_0_0j5
  · exact n13080_0_0j6
  · exact n13080_0_0j7
  · exact n13080_0_0j8
  · exact n13080_0_0j9
  · exact n13080_0_0j10
private theorem n13081_0_0j0 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t0
private theorem n13081_0_0j1 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t1
private theorem n13081_0_0j2 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t2
private theorem n13081_0_0j3 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t3
private theorem n13081_0_0j5 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t5
private theorem n13081_0_0j6 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13081_0_0v (fun _ => activeSpan197) n13081_0_0t6
private theorem n13081_0_0j7 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t7
private theorem n13081_0_0j8 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t8
private theorem n13081_0_0j9 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13081_0_0v (by simp) n13081_0_0t9
private theorem n13081_0_0j4 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13081_valid endpointValue13082_valid endpointPass13081_4
private theorem n13081_0_0j10 : SpanFeatureComponent (atomOwner ⟨13081,by decide⟩) 197 (⟨6331,6400,by decide,by decide⟩ : ℚ) (⟨668,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13081_valid endpointValue13082_valid endpointPass13081_10
theorem atomReplay13081 : Numerics.SpanFeatureBounds (atomOwner ⟨13081,by decide⟩) (atomSpan ⟨13081,by decide⟩) (atomLeft ⟨13081,by decide⟩) (atomRight ⟨13081,by decide⟩) := by
  have hs : atomSpan ⟨13081,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13081,by decide⟩ = (⟨6331,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13081,by decide⟩ = (⟨668,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13081_0_0j0
  · exact n13081_0_0j1
  · exact n13081_0_0j2
  · exact n13081_0_0j3
  · exact n13081_0_0j4
  · exact n13081_0_0j5
  · exact n13081_0_0j6
  · exact n13081_0_0j7
  · exact n13081_0_0j8
  · exact n13081_0_0j9
  · exact n13081_0_0j10
private theorem n13082_0_0j0 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t0
private theorem n13082_0_0j1 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t1
private theorem n13082_0_0j2 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t2
private theorem n13082_0_0j3 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t3
private theorem n13082_0_0j6 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes197) n13082_0_0v (fun _ => activeSpan197) n13082_0_0t6
private theorem n13082_0_0j7 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t7
private theorem n13082_0_0j8 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t8
private theorem n13082_0_0j9 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_0_0v (by simp) n13082_0_0t9
private theorem n13082_1_0j5 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨34211,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_1_0v (by simp) n13082_1_0t5
private theorem n13082_2_2j5 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨34211,34560,by decide,by decide⟩ : ℚ) (⟨1368541,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_2_2v (by simp) n13082_2_2t5
private theorem n13082_2_3j5 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨1368541,1382400,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13082_2_3v (by simp) n13082_2_3t5
private theorem n13082_1_1j5 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨34211,34560,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13082_2_2j5 n13082_2_3j5
private theorem n13082_0_0j5 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13082_1_0j5 n13082_1_1j5
private theorem n13082_0_0j4 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion212.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13082_valid endpointValue13083_valid endpointPass13082_4
private theorem n13082_0_0j10 : SpanFeatureComponent (atomOwner ⟨13082,by decide⟩) 197 (⟨668,675,by decide,by decide⟩ : ℚ) (⟨99,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion365.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13082_valid endpointValue13083_valid endpointPass13082_10
theorem atomReplay13082 : Numerics.SpanFeatureBounds (atomOwner ⟨13082,by decide⟩) (atomSpan ⟨13082,by decide⟩) (atomLeft ⟨13082,by decide⟩) (atomRight ⟨13082,by decide⟩) := by
  have hs : atomSpan ⟨13082,by decide⟩ = 197 := by decide +kernel
  have hl : atomLeft ⟨13082,by decide⟩ = (⟨668,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13082,by decide⟩ = (⟨99,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13082_0_0j0
  · exact n13082_0_0j1
  · exact n13082_0_0j2
  · exact n13082_0_0j3
  · exact n13082_0_0j4
  · exact n13082_0_0j5
  · exact n13082_0_0j6
  · exact n13082_0_0j7
  · exact n13082_0_0j8
  · exact n13082_0_0j9
  · exact n13082_0_0j10
private theorem n13083_0_0j0 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t0
private theorem n13083_0_0j1 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t1
private theorem n13083_0_0j2 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t2
private theorem n13083_0_0j3 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t3
private theorem n13083_0_0j5 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t5
private theorem n13083_0_0j6 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13083_0_0v (fun _ => activeSpan198) n13083_0_0t6
private theorem n13083_0_0j7 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t7
private theorem n13083_0_0j8 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t8
private theorem n13083_0_0j9 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13083_0_0v (by simp) n13083_0_0t9
private theorem n13083_0_0j4 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13083_valid endpointValue13084_valid endpointPass13083_4
private theorem n13083_0_0j10 : SpanFeatureComponent (atomOwner ⟨13083,by decide⟩) 198 (⟨99,100,by decide,by decide⟩ : ℚ) (⟨171089,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13083_valid endpointValue13084_valid endpointPass13083_10
theorem atomReplay13083 : Numerics.SpanFeatureBounds (atomOwner ⟨13083,by decide⟩) (atomSpan ⟨13083,by decide⟩) (atomLeft ⟨13083,by decide⟩) (atomRight ⟨13083,by decide⟩) := by
  have hs : atomSpan ⟨13083,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13083,by decide⟩ = (⟨99,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13083,by decide⟩ = (⟨171089,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13083_0_0j0
  · exact n13083_0_0j1
  · exact n13083_0_0j2
  · exact n13083_0_0j3
  · exact n13083_0_0j4
  · exact n13083_0_0j5
  · exact n13083_0_0j6
  · exact n13083_0_0j7
  · exact n13083_0_0j8
  · exact n13083_0_0j9
  · exact n13083_0_0j10
private theorem n13084_0_0j0 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t0
private theorem n13084_0_0j1 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t1
private theorem n13084_0_0j2 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t2
private theorem n13084_0_0j3 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t3
private theorem n13084_0_0j5 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t5
private theorem n13084_0_0j6 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13084_0_0v (fun _ => activeSpan198) n13084_0_0t6
private theorem n13084_0_0j7 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t7
private theorem n13084_0_0j8 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t8
private theorem n13084_0_0j9 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13084_0_0v (by simp) n13084_0_0t9
private theorem n13084_0_0j4 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13084_valid endpointValue13085_valid endpointPass13084_4
private theorem n13084_0_0j10 : SpanFeatureComponent (atomOwner ⟨13084,by decide⟩) 198 (⟨171089,172800,by decide,by decide⟩ : ℚ) (⟨1337,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13084_valid endpointValue13085_valid endpointPass13084_10
theorem atomReplay13084 : Numerics.SpanFeatureBounds (atomOwner ⟨13084,by decide⟩) (atomSpan ⟨13084,by decide⟩) (atomLeft ⟨13084,by decide⟩) (atomRight ⟨13084,by decide⟩) := by
  have hs : atomSpan ⟨13084,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13084,by decide⟩ = (⟨171089,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13084,by decide⟩ = (⟨1337,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13084_0_0j0
  · exact n13084_0_0j1
  · exact n13084_0_0j2
  · exact n13084_0_0j3
  · exact n13084_0_0j4
  · exact n13084_0_0j5
  · exact n13084_0_0j6
  · exact n13084_0_0j7
  · exact n13084_0_0j8
  · exact n13084_0_0j9
  · exact n13084_0_0j10
private theorem n13085_0_0j0 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t0
private theorem n13085_0_0j1 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t1
private theorem n13085_0_0j2 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t2
private theorem n13085_0_0j3 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t3
private theorem n13085_0_0j5 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t5
private theorem n13085_0_0j6 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13085_0_0v (fun _ => activeSpan198) n13085_0_0t6
private theorem n13085_0_0j7 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t7
private theorem n13085_0_0j8 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t8
private theorem n13085_0_0j9 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13085_0_0v (by simp) n13085_0_0t9
private theorem n13085_0_0j4 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13085_valid endpointValue13086_valid endpointPass13085_4
private theorem n13085_0_0j10 : SpanFeatureComponent (atomOwner ⟨13085,by decide⟩) 198 (⟨1337,1350,by decide,by decide⟩ : ℚ) (⟨1369351,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13085_valid endpointValue13086_valid endpointPass13085_10
theorem atomReplay13085 : Numerics.SpanFeatureBounds (atomOwner ⟨13085,by decide⟩) (atomSpan ⟨13085,by decide⟩) (atomLeft ⟨13085,by decide⟩) (atomRight ⟨13085,by decide⟩) := by
  have hs : atomSpan ⟨13085,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13085,by decide⟩ = (⟨1337,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13085,by decide⟩ = (⟨1369351,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13085_0_0j0
  · exact n13085_0_0j1
  · exact n13085_0_0j2
  · exact n13085_0_0j3
  · exact n13085_0_0j4
  · exact n13085_0_0j5
  · exact n13085_0_0j6
  · exact n13085_0_0j7
  · exact n13085_0_0j8
  · exact n13085_0_0j9
  · exact n13085_0_0j10
private theorem n13086_0_0j0 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t0
private theorem n13086_0_0j1 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t1
private theorem n13086_0_0j2 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t2
private theorem n13086_0_0j3 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t3
private theorem n13086_0_0j5 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t5
private theorem n13086_0_0j6 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13086_0_0v (fun _ => activeSpan198) n13086_0_0t6
private theorem n13086_0_0j7 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t7
private theorem n13086_0_0j8 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t8
private theorem n13086_0_0j9 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13086_0_0v (by simp) n13086_0_0t9
private theorem n13086_0_0j4 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13086_valid endpointValue13087_valid endpointPass13086_4
private theorem n13086_0_0j10 : SpanFeatureComponent (atomOwner ⟨13086,by decide⟩) 198 (⟨1369351,1382400,by decide,by decide⟩ : ℚ) (⟨6341,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13086_valid endpointValue13087_valid endpointPass13086_10
theorem atomReplay13086 : Numerics.SpanFeatureBounds (atomOwner ⟨13086,by decide⟩) (atomSpan ⟨13086,by decide⟩) (atomLeft ⟨13086,by decide⟩) (atomRight ⟨13086,by decide⟩) := by
  have hs : atomSpan ⟨13086,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13086,by decide⟩ = (⟨1369351,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13086,by decide⟩ = (⟨6341,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13086_0_0j0
  · exact n13086_0_0j1
  · exact n13086_0_0j2
  · exact n13086_0_0j3
  · exact n13086_0_0j4
  · exact n13086_0_0j5
  · exact n13086_0_0j6
  · exact n13086_0_0j7
  · exact n13086_0_0j8
  · exact n13086_0_0j9
  · exact n13086_0_0j10
private theorem n13087_0_0j0 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t0
private theorem n13087_0_0j1 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t1
private theorem n13087_0_0j2 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t2
private theorem n13087_0_0j3 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t3
private theorem n13087_0_0j5 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t5
private theorem n13087_0_0j6 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes198) n13087_0_0v (fun _ => activeSpan198) n13087_0_0t6
private theorem n13087_0_0j7 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t7
private theorem n13087_0_0j8 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t8
private theorem n13087_0_0j9 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13087_0_0v (by simp) n13087_0_0t9
private theorem n13087_0_0j4 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion213.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13087_valid endpointValue13088_valid endpointPass13087_4
private theorem n13087_0_0j10 : SpanFeatureComponent (atomOwner ⟨13087,by decide⟩) 198 (⟨6341,6400,by decide,by decide⟩ : ℚ) (⟨10958579,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion366.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13087_valid endpointValue13088_valid endpointPass13087_10
theorem atomReplay13087 : Numerics.SpanFeatureBounds (atomOwner ⟨13087,by decide⟩) (atomSpan ⟨13087,by decide⟩) (atomLeft ⟨13087,by decide⟩) (atomRight ⟨13087,by decide⟩) := by
  have hs : atomSpan ⟨13087,by decide⟩ = 198 := by decide +kernel
  have hl : atomLeft ⟨13087,by decide⟩ = (⟨6341,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13087,by decide⟩ = (⟨10958579,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13087_0_0j0
  · exact n13087_0_0j1
  · exact n13087_0_0j2
  · exact n13087_0_0j3
  · exact n13087_0_0j4
  · exact n13087_0_0j5
  · exact n13087_0_0j6
  · exact n13087_0_0j7
  · exact n13087_0_0j8
  · exact n13087_0_0j9
  · exact n13087_0_0j10

theorem replayPart408 : CoversIndices AtomReplayed 13056 13088 := by
  refine coversIndices_of_fin (P := AtomReplayed) 13056 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay13056
  · intro h
    exact atomReplay13057
  · intro h
    exact atomReplay13058
  · intro h
    exact atomReplay13059
  · intro h
    exact atomReplay13060
  · intro h
    exact atomReplay13061
  · intro h
    exact atomReplay13062
  · intro h
    exact atomReplay13063
  · intro h
    exact atomReplay13064
  · intro h
    exact atomReplay13065
  · intro h
    exact atomReplay13066
  · intro h
    exact atomReplay13067
  · intro h
    exact atomReplay13068
  · intro h
    exact atomReplay13069
  · intro h
    exact atomReplay13070
  · intro h
    exact atomReplay13071
  · intro h
    exact atomReplay13072
  · intro h
    exact atomReplay13073
  · intro h
    exact atomReplay13074
  · intro h
    exact atomReplay13075
  · intro h
    exact atomReplay13076
  · intro h
    exact atomReplay13077
  · intro h
    exact atomReplay13078
  · intro h
    exact atomReplay13079
  · intro h
    exact atomReplay13080
  · intro h
    exact atomReplay13081
  · intro h
    exact atomReplay13082
  · intro h
    exact atomReplay13083
  · intro h
    exact atomReplay13084
  · intro h
    exact atomReplay13085
  · intro h
    exact atomReplay13086
  · intro h
    exact atomReplay13087
end Frankl.CertificateFeature
