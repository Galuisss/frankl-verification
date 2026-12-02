import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part097
import Frankl.CertificateFeatureReplay.Part095
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3104_0_0j0 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t0
private theorem n3104_0_0j1 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t1
private theorem n3104_0_0j2 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t2
private theorem n3104_0_0j3 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t3
private theorem n3104_0_0j5 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t5
private theorem n3104_0_0j6 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3104_0_0v (fun _ => activeSpan125) n3104_0_0t6
private theorem n3104_0_0j7 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t7
private theorem n3104_0_0j8 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t8
private theorem n3104_0_0j9 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3104_0_0v (by simp) n3104_0_0t9
private theorem n3104_0_0j4 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3104_valid endpointValue3105_valid endpointPass3104_4
private theorem n3104_0_0j10 : SpanFeatureComponent (atomOwner ⟨3104,by decide⟩) 125 (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3104_valid endpointValue3105_valid endpointPass3104_10
theorem atomReplay3104 : Numerics.SpanFeatureBounds (atomOwner ⟨3104,by decide⟩) (atomSpan ⟨3104,by decide⟩) (atomLeft ⟨3104,by decide⟩) (atomRight ⟨3104,by decide⟩) := by
  have hs : atomSpan ⟨3104,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3104,by decide⟩ = (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3104,by decide⟩ = (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3104_0_0j0
  · exact n3104_0_0j1
  · exact n3104_0_0j2
  · exact n3104_0_0j3
  · exact n3104_0_0j4
  · exact n3104_0_0j5
  · exact n3104_0_0j6
  · exact n3104_0_0j7
  · exact n3104_0_0j8
  · exact n3104_0_0j9
  · exact n3104_0_0j10
private theorem n3105_0_0j0 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t0
private theorem n3105_0_0j1 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t1
private theorem n3105_0_0j2 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t2
private theorem n3105_0_0j3 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t3
private theorem n3105_0_0j5 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t5
private theorem n3105_0_0j6 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3105_0_0v (fun _ => activeSpan125) n3105_0_0t6
private theorem n3105_0_0j7 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t7
private theorem n3105_0_0j8 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t8
private theorem n3105_0_0j9 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3105_0_0v (by simp) n3105_0_0t9
private theorem n3105_0_0j4 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3105_valid endpointValue3106_valid endpointPass3105_4
private theorem n3105_0_0j10 : SpanFeatureComponent (atomOwner ⟨3105,by decide⟩) 125 (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3105_valid endpointValue3106_valid endpointPass3105_10
theorem atomReplay3105 : Numerics.SpanFeatureBounds (atomOwner ⟨3105,by decide⟩) (atomSpan ⟨3105,by decide⟩) (atomLeft ⟨3105,by decide⟩) (atomRight ⟨3105,by decide⟩) := by
  have hs : atomSpan ⟨3105,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3105,by decide⟩ = (⟨3542045777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3105,by decide⟩ = (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3105_0_0j0
  · exact n3105_0_0j1
  · exact n3105_0_0j2
  · exact n3105_0_0j3
  · exact n3105_0_0j4
  · exact n3105_0_0j5
  · exact n3105_0_0j6
  · exact n3105_0_0j7
  · exact n3105_0_0j8
  · exact n3105_0_0j9
  · exact n3105_0_0j10
private theorem n3106_0_0j0 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t0
private theorem n3106_0_0j1 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t1
private theorem n3106_0_0j2 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t2
private theorem n3106_0_0j3 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t3
private theorem n3106_0_0j5 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t5
private theorem n3106_0_0j6 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3106_0_0v (fun _ => activeSpan125) n3106_0_0t6
private theorem n3106_0_0j7 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t7
private theorem n3106_0_0j8 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t8
private theorem n3106_0_0j9 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3106_0_0v (by simp) n3106_0_0t9
private theorem n3106_0_0j4 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3106_valid endpointValue3107_valid endpointPass3106_4
private theorem n3106_0_0j10 : SpanFeatureComponent (atomOwner ⟨3106,by decide⟩) 125 (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) (⟨34591,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3106_valid endpointValue3107_valid endpointPass3106_10
theorem atomReplay3106 : Numerics.SpanFeatureBounds (atomOwner ⟨3106,by decide⟩) (atomSpan ⟨3106,by decide⟩) (atomLeft ⟨3106,by decide⟩) (atomRight ⟨3106,by decide⟩) := by
  have hs : atomSpan ⟨3106,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3106,by decide⟩ = (⟨1049505779,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3106,by decide⟩ = (⟨34591,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3106_0_0j0
  · exact n3106_0_0j1
  · exact n3106_0_0j2
  · exact n3106_0_0j3
  · exact n3106_0_0j4
  · exact n3106_0_0j5
  · exact n3106_0_0j6
  · exact n3106_0_0j7
  · exact n3106_0_0j8
  · exact n3106_0_0j9
  · exact n3106_0_0j10
private theorem n3107_0_0j0 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t0
private theorem n3107_0_0j1 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t1
private theorem n3107_0_0j2 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t2
private theorem n3107_0_0j3 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t3
private theorem n3107_0_0j5 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t5
private theorem n3107_0_0j6 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3107_0_0v (fun _ => activeSpan125) n3107_0_0t6
private theorem n3107_0_0j7 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t7
private theorem n3107_0_0j8 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t8
private theorem n3107_0_0j9 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3107_0_0v (by simp) n3107_0_0t9
private theorem n3107_0_0j4 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3107_valid endpointValue3108_valid endpointPass3107_4
private theorem n3107_0_0j10 : SpanFeatureComponent (atomOwner ⟨3107,by decide⟩) 125 (⟨34591,55296,by decide,by decide⟩ : ℚ) (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3107_valid endpointValue3108_valid endpointPass3107_10
theorem atomReplay3107 : Numerics.SpanFeatureBounds (atomOwner ⟨3107,by decide⟩) (atomSpan ⟨3107,by decide⟩) (atomLeft ⟨3107,by decide⟩) (atomRight ⟨3107,by decide⟩) := by
  have hs : atomSpan ⟨3107,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3107,by decide⟩ = (⟨34591,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3107,by decide⟩ = (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3107_0_0j0
  · exact n3107_0_0j1
  · exact n3107_0_0j2
  · exact n3107_0_0j3
  · exact n3107_0_0j4
  · exact n3107_0_0j5
  · exact n3107_0_0j6
  · exact n3107_0_0j7
  · exact n3107_0_0j8
  · exact n3107_0_0j9
  · exact n3107_0_0j10
private theorem n3108_0_0j0 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t0
private theorem n3108_0_0j1 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t1
private theorem n3108_0_0j2 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t2
private theorem n3108_0_0j3 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t3
private theorem n3108_0_0j5 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t5
private theorem n3108_0_0j6 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3108_0_0v (fun _ => activeSpan125) n3108_0_0t6
private theorem n3108_0_0j7 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t7
private theorem n3108_0_0j8 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t8
private theorem n3108_0_0j9 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3108_0_0v (by simp) n3108_0_0t9
private theorem n3108_0_0j4 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3108_valid endpointValue3109_valid endpointPass3108_4
private theorem n3108_0_0j10 : SpanFeatureComponent (atomOwner ⟨3108,by decide⟩) 125 (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) (⟨26238457,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3108_valid endpointValue3109_valid endpointPass3108_10
theorem atomReplay3108 : Numerics.SpanFeatureBounds (atomOwner ⟨3108,by decide⟩) (atomSpan ⟨3108,by decide⟩) (atomLeft ⟨3108,by decide⟩) (atomRight ⟨3108,by decide⟩) := by
  have hs : atomSpan ⟨3108,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3108,by decide⟩ = (⟨28337239711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3108,by decide⟩ = (⟨26238457,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3108_0_0j0
  · exact n3108_0_0j1
  · exact n3108_0_0j2
  · exact n3108_0_0j3
  · exact n3108_0_0j4
  · exact n3108_0_0j5
  · exact n3108_0_0j6
  · exact n3108_0_0j7
  · exact n3108_0_0j8
  · exact n3108_0_0j9
  · exact n3108_0_0j10
private theorem n3109_0_0j0 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t0
private theorem n3109_0_0j1 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t1
private theorem n3109_0_0j2 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t2
private theorem n3109_0_0j3 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t3
private theorem n3109_0_0j5 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t5
private theorem n3109_0_0j6 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3109_0_0v (fun _ => activeSpan125) n3109_0_0t6
private theorem n3109_0_0j7 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t7
private theorem n3109_0_0j8 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t8
private theorem n3109_0_0j9 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3109_0_0v (by simp) n3109_0_0t9
private theorem n3109_0_0j4 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3109_valid endpointValue3110_valid endpointPass3109_4
private theorem n3109_0_0j10 : SpanFeatureComponent (atomOwner ⟨3109,by decide⟩) 125 (⟨26238457,41943040,by decide,by decide⟩ : ℚ) (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3109_valid endpointValue3110_valid endpointPass3109_10
theorem atomReplay3109 : Numerics.SpanFeatureBounds (atomOwner ⟨3109,by decide⟩) (atomSpan ⟨3109,by decide⟩) (atomLeft ⟨3109,by decide⟩) (atomRight ⟨3109,by decide⟩) := by
  have hs : atomSpan ⟨3109,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3109,by decide⟩ = (⟨26238457,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3109,by decide⟩ = (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3109_0_0j0
  · exact n3109_0_0j1
  · exact n3109_0_0j2
  · exact n3109_0_0j3
  · exact n3109_0_0j4
  · exact n3109_0_0j5
  · exact n3109_0_0j6
  · exact n3109_0_0j7
  · exact n3109_0_0j8
  · exact n3109_0_0j9
  · exact n3109_0_0j10
private theorem n3110_0_0j0 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t0
private theorem n3110_0_0j1 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t1
private theorem n3110_0_0j2 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t2
private theorem n3110_0_0j3 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t3
private theorem n3110_0_0j5 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t5
private theorem n3110_0_0j6 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3110_0_0v (fun _ => activeSpan125) n3110_0_0t6
private theorem n3110_0_0j7 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t7
private theorem n3110_0_0j8 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t8
private theorem n3110_0_0j9 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3110_0_0v (by simp) n3110_0_0t9
private theorem n3110_0_0j4 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3110_valid endpointValue3111_valid endpointPass3110_4
private theorem n3110_0_0j10 : SpanFeatureComponent (atomOwner ⟨3110,by decide⟩) 125 (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) (⟨442783207,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3110_valid endpointValue3111_valid endpointPass3110_10
theorem atomReplay3110 : Numerics.SpanFeatureBounds (atomOwner ⟨3110,by decide⟩) (atomSpan ⟨3110,by decide⟩) (atomLeft ⟨3110,by decide⟩) (atomRight ⟨3110,by decide⟩) := by
  have hs : atomSpan ⟨3110,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3110,by decide⟩ = (⟨28337828741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3110,by decide⟩ = (⟨442783207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3110_0_0j0
  · exact n3110_0_0j1
  · exact n3110_0_0j2
  · exact n3110_0_0j3
  · exact n3110_0_0j4
  · exact n3110_0_0j5
  · exact n3110_0_0j6
  · exact n3110_0_0j7
  · exact n3110_0_0j8
  · exact n3110_0_0j9
  · exact n3110_0_0j10
private theorem n3111_0_0j0 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t0
private theorem n3111_0_0j1 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t1
private theorem n3111_0_0j2 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t2
private theorem n3111_0_0j3 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t3
private theorem n3111_0_0j5 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t5
private theorem n3111_0_0j6 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3111_0_0v (fun _ => activeSpan125) n3111_0_0t6
private theorem n3111_0_0j7 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t7
private theorem n3111_0_0j8 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t8
private theorem n3111_0_0j9 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3111_0_0v (by simp) n3111_0_0t9
private theorem n3111_0_0j4 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3111_valid endpointValue3112_valid endpointPass3111_4
private theorem n3111_0_0j10 : SpanFeatureComponent (atomOwner ⟨3111,by decide⟩) 125 (⟨442783207,707788800,by decide,by decide⟩ : ℚ) (⟨41982849,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3111_valid endpointValue3112_valid endpointPass3111_10
theorem atomReplay3111 : Numerics.SpanFeatureBounds (atomOwner ⟨3111,by decide⟩) (atomSpan ⟨3111,by decide⟩) (atomLeft ⟨3111,by decide⟩) (atomRight ⟨3111,by decide⟩) := by
  have hs : atomSpan ⟨3111,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3111,by decide⟩ = (⟨442783207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3111,by decide⟩ = (⟨41982849,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3111_0_0j0
  · exact n3111_0_0j1
  · exact n3111_0_0j2
  · exact n3111_0_0j3
  · exact n3111_0_0j4
  · exact n3111_0_0j5
  · exact n3111_0_0j6
  · exact n3111_0_0j7
  · exact n3111_0_0j8
  · exact n3111_0_0j9
  · exact n3111_0_0j10
private theorem n3112_0_0j0 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t0
private theorem n3112_0_0j1 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t1
private theorem n3112_0_0j2 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t2
private theorem n3112_0_0j3 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t3
private theorem n3112_0_0j5 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t5
private theorem n3112_0_0j6 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3112_0_0v (fun _ => activeSpan125) n3112_0_0t6
private theorem n3112_0_0j7 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t7
private theorem n3112_0_0j8 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t8
private theorem n3112_0_0j9 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3112_0_0v (by simp) n3112_0_0t9
private theorem n3112_0_0j4 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3112_valid endpointValue3113_valid endpointPass3112_4
private theorem n3112_0_0j10 : SpanFeatureComponent (atomOwner ⟨3112,by decide⟩) 125 (⟨41982849,67108864,by decide,by decide⟩ : ℚ) (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3112_valid endpointValue3113_valid endpointPass3112_10
theorem atomReplay3112 : Numerics.SpanFeatureBounds (atomOwner ⟨3112,by decide⟩) (atomSpan ⟨3112,by decide⟩) (atomLeft ⟨3112,by decide⟩) (atomRight ⟨3112,by decide⟩) := by
  have hs : atomSpan ⟨3112,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3112,by decide⟩ = (⟨41982849,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3112,by decide⟩ = (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3112_0_0j0
  · exact n3112_0_0j1
  · exact n3112_0_0j2
  · exact n3112_0_0j3
  · exact n3112_0_0j4
  · exact n3112_0_0j5
  · exact n3112_0_0j6
  · exact n3112_0_0j7
  · exact n3112_0_0j8
  · exact n3112_0_0j9
  · exact n3112_0_0j10
private theorem n3113_0_0j0 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t0
private theorem n3113_0_0j1 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t1
private theorem n3113_0_0j2 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t2
private theorem n3113_0_0j3 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t3
private theorem n3113_0_0j5 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t5
private theorem n3113_0_0j6 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3113_0_0v (fun _ => activeSpan125) n3113_0_0t6
private theorem n3113_0_0j7 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t7
private theorem n3113_0_0j8 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t8
private theorem n3113_0_0j9 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3113_0_0v (by simp) n3113_0_0t9
private theorem n3113_0_0j4 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3113_valid endpointValue3114_valid endpointPass3113_4
private theorem n3113_0_0j10 : SpanFeatureComponent (atomOwner ⟨3113,by decide⟩) 125 (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3113_valid endpointValue3114_valid endpointPass3113_10
theorem atomReplay3113 : Numerics.SpanFeatureBounds (atomOwner ⟨3113,by decide⟩) (atomSpan ⟨3113,by decide⟩) (atomLeft ⟨3113,by decide⟩) (atomRight ⟨3113,by decide⟩) := by
  have hs : atomSpan ⟨3113,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3113,by decide⟩ = (⟨3542340277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3113,by decide⟩ = (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3113_0_0j0
  · exact n3113_0_0j1
  · exact n3113_0_0j2
  · exact n3113_0_0j3
  · exact n3113_0_0j4
  · exact n3113_0_0j5
  · exact n3113_0_0j6
  · exact n3113_0_0j7
  · exact n3113_0_0j8
  · exact n3113_0_0j9
  · exact n3113_0_0j10
private theorem n3114_0_0j0 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t0
private theorem n3114_0_0j1 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t1
private theorem n3114_0_0j2 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t2
private theorem n3114_0_0j3 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t3
private theorem n3114_0_0j5 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t5
private theorem n3114_0_0j6 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3114_0_0v (fun _ => activeSpan125) n3114_0_0t6
private theorem n3114_0_0j7 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t7
private theorem n3114_0_0j8 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t8
private theorem n3114_0_0j9 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3114_0_0v (by simp) n3114_0_0t9
private theorem n3114_0_0j4 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3114_valid endpointValue3115_valid endpointPass3114_4
private theorem n3114_0_0j10 : SpanFeatureComponent (atomOwner ⟨3114,by decide⟩) 125 (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) (⟨2050009,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3114_valid endpointValue3115_valid endpointPass3114_10
theorem atomReplay3114 : Numerics.SpanFeatureBounds (atomOwner ⟨3114,by decide⟩) (atomSpan ⟨3114,by decide⟩) (atomLeft ⟨3114,by decide⟩) (atomRight ⟨3114,by decide⟩) := by
  have hs : atomSpan ⟨3114,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3114,by decide⟩ = (⟨5667804533,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3114,by decide⟩ = (⟨2050009,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3114_0_0j0
  · exact n3114_0_0j1
  · exact n3114_0_0j2
  · exact n3114_0_0j3
  · exact n3114_0_0j4
  · exact n3114_0_0j5
  · exact n3114_0_0j6
  · exact n3114_0_0j7
  · exact n3114_0_0j8
  · exact n3114_0_0j9
  · exact n3114_0_0j10
private theorem n3115_0_0j0 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t0
private theorem n3115_0_0j1 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t1
private theorem n3115_0_0j2 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t2
private theorem n3115_0_0j3 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t3
private theorem n3115_0_0j5 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t5
private theorem n3115_0_0j6 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3115_0_0v (fun _ => activeSpan125) n3115_0_0t6
private theorem n3115_0_0j7 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t7
private theorem n3115_0_0j8 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t8
private theorem n3115_0_0j9 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3115_0_0v (by simp) n3115_0_0t9
private theorem n3115_0_0j4 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3115_valid endpointValue3116_valid endpointPass3115_4
private theorem n3115_0_0j10 : SpanFeatureComponent (atomOwner ⟨3115,by decide⟩) 125 (⟨2050009,3276800,by decide,by decide⟩ : ℚ) (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3115_valid endpointValue3116_valid endpointPass3115_10
theorem atomReplay3115 : Numerics.SpanFeatureBounds (atomOwner ⟨3115,by decide⟩) (atomSpan ⟨3115,by decide⟩) (atomLeft ⟨3115,by decide⟩) (atomRight ⟨3115,by decide⟩) := by
  have hs : atomSpan ⟨3115,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3115,by decide⟩ = (⟨2050009,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3115,by decide⟩ = (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3115_0_0j0
  · exact n3115_0_0j1
  · exact n3115_0_0j2
  · exact n3115_0_0j3
  · exact n3115_0_0j4
  · exact n3115_0_0j5
  · exact n3115_0_0j6
  · exact n3115_0_0j7
  · exact n3115_0_0j8
  · exact n3115_0_0j9
  · exact n3115_0_0j10
private theorem n3116_0_0j0 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t0
private theorem n3116_0_0j1 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t1
private theorem n3116_0_0j2 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t2
private theorem n3116_0_0j3 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t3
private theorem n3116_0_0j5 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t5
private theorem n3116_0_0j6 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3116_0_0v (fun _ => activeSpan125) n3116_0_0t6
private theorem n3116_0_0j7 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t7
private theorem n3116_0_0j8 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t8
private theorem n3116_0_0j9 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3116_0_0v (by simp) n3116_0_0t9
private theorem n3116_0_0j4 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3116_valid endpointValue3117_valid endpointPass3116_4
private theorem n3116_0_0j10 : SpanFeatureComponent (atomOwner ⟨3116,by decide⟩) 125 (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) (⟨141699659,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3116_valid endpointValue3117_valid endpointPass3116_10
theorem atomReplay3116 : Numerics.SpanFeatureBounds (atomOwner ⟨3116,by decide⟩) (atomSpan ⟨3116,by decide⟩) (atomLeft ⟨3116,by decide⟩) (atomRight ⟨3116,by decide⟩) := by
  have hs : atomSpan ⟨3116,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3116,by decide⟩ = (⟨28339627463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3116,by decide⟩ = (⟨141699659,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3116_0_0j0
  · exact n3116_0_0j1
  · exact n3116_0_0j2
  · exact n3116_0_0j3
  · exact n3116_0_0j4
  · exact n3116_0_0j5
  · exact n3116_0_0j6
  · exact n3116_0_0j7
  · exact n3116_0_0j8
  · exact n3116_0_0j9
  · exact n3116_0_0j10
private theorem n3117_0_0j0 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t0
private theorem n3117_0_0j1 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t1
private theorem n3117_0_0j2 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t2
private theorem n3117_0_0j3 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t3
private theorem n3117_0_0j5 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t5
private theorem n3117_0_0j6 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3117_0_0v (fun _ => activeSpan125) n3117_0_0t6
private theorem n3117_0_0j7 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t7
private theorem n3117_0_0j8 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t8
private theorem n3117_0_0j9 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3117_0_0v (by simp) n3117_0_0t9
private theorem n3117_0_0j4 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3117_valid endpointValue3118_valid endpointPass3117_4
private theorem n3117_0_0j10 : SpanFeatureComponent (atomOwner ⟨3117,by decide⟩) 125 (⟨141699659,226492416,by decide,by decide⟩ : ℚ) (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3117_valid endpointValue3118_valid endpointPass3117_10
theorem atomReplay3117 : Numerics.SpanFeatureBounds (atomOwner ⟨3117,by decide⟩) (atomSpan ⟨3117,by decide⟩) (atomLeft ⟨3117,by decide⟩) (atomRight ⟨3117,by decide⟩) := by
  have hs : atomSpan ⟨3117,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3117,by decide⟩ = (⟨141699659,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3117,by decide⟩ = (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3117_0_0j0
  · exact n3117_0_0j1
  · exact n3117_0_0j2
  · exact n3117_0_0j3
  · exact n3117_0_0j4
  · exact n3117_0_0j5
  · exact n3117_0_0j6
  · exact n3117_0_0j7
  · exact n3117_0_0j8
  · exact n3117_0_0j9
  · exact n3117_0_0j10
private theorem n3118_0_0j0 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t0
private theorem n3118_0_0j1 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t1
private theorem n3118_0_0j2 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t2
private theorem n3118_0_0j3 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t3
private theorem n3118_0_0j5 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t5
private theorem n3118_0_0j6 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3118_0_0v (fun _ => activeSpan125) n3118_0_0t6
private theorem n3118_0_0j7 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t7
private theorem n3118_0_0j8 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t8
private theorem n3118_0_0j9 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3118_0_0v (by simp) n3118_0_0t9
private theorem n3118_0_0j4 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3118_valid endpointValue3119_valid endpointPass3118_4
private theorem n3118_0_0j10 : SpanFeatureComponent (atomOwner ⟨3118,by decide⟩) 125 (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) (⟨88564201,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3118_valid endpointValue3119_valid endpointPass3118_10
theorem atomReplay3118 : Numerics.SpanFeatureBounds (atomOwner ⟨3118,by decide⟩) (atomSpan ⟨3118,by decide⟩) (atomLeft ⟨3118,by decide⟩) (atomRight ⟨3118,by decide⟩) := by
  have hs : atomSpan ⟨3118,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3118,by decide⟩ = (⟨1049638423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3118,by decide⟩ = (⟨88564201,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3118_0_0j0
  · exact n3118_0_0j1
  · exact n3118_0_0j2
  · exact n3118_0_0j3
  · exact n3118_0_0j4
  · exact n3118_0_0j5
  · exact n3118_0_0j6
  · exact n3118_0_0j7
  · exact n3118_0_0j8
  · exact n3118_0_0j9
  · exact n3118_0_0j10
private theorem n3119_0_0j0 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t0
private theorem n3119_0_0j1 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t1
private theorem n3119_0_0j2 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t2
private theorem n3119_0_0j3 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t3
private theorem n3119_0_0j5 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t5
private theorem n3119_0_0j6 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3119_0_0v (fun _ => activeSpan125) n3119_0_0t6
private theorem n3119_0_0j7 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t7
private theorem n3119_0_0j8 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t8
private theorem n3119_0_0j9 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3119_0_0v (by simp) n3119_0_0t9
private theorem n3119_0_0j4 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3119_valid endpointValue3120_valid endpointPass3119_4
private theorem n3119_0_0j10 : SpanFeatureComponent (atomOwner ⟨3119,by decide⟩) 125 (⟨88564201,141557760,by decide,by decide⟩ : ℚ) (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3119_valid endpointValue3120_valid endpointPass3119_10
theorem atomReplay3119 : Numerics.SpanFeatureBounds (atomOwner ⟨3119,by decide⟩) (atomSpan ⟨3119,by decide⟩) (atomLeft ⟨3119,by decide⟩) (atomRight ⟨3119,by decide⟩) := by
  have hs : atomSpan ⟨3119,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3119,by decide⟩ = (⟨88564201,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3119,by decide⟩ = (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3119_0_0j0
  · exact n3119_0_0j1
  · exact n3119_0_0j2
  · exact n3119_0_0j3
  · exact n3119_0_0j4
  · exact n3119_0_0j5
  · exact n3119_0_0j6
  · exact n3119_0_0j7
  · exact n3119_0_0j8
  · exact n3119_0_0j9
  · exact n3119_0_0j10
private theorem n3120_0_0j0 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t0
private theorem n3120_0_0j1 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t1
private theorem n3120_0_0j2 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t2
private theorem n3120_0_0j3 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t3
private theorem n3120_0_0j5 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t5
private theorem n3120_0_0j6 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3120_0_0v (fun _ => activeSpan125) n3120_0_0t6
private theorem n3120_0_0j7 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t7
private theorem n3120_0_0j8 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t8
private theorem n3120_0_0j9 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3120_0_0v (by simp) n3120_0_0t9
private theorem n3120_0_0j4 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3120_valid endpointValue3121_valid endpointPass3120_4
private theorem n3120_0_0j10 : SpanFeatureComponent (atomOwner ⟨3120,by decide⟩) 125 (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) (⟨131209083,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3120_valid endpointValue3121_valid endpointPass3120_10
theorem atomReplay3120 : Numerics.SpanFeatureBounds (atomOwner ⟨3120,by decide⟩) (atomSpan ⟨3120,by decide⟩) (atomLeft ⟨3120,by decide⟩) (atomRight ⟨3120,by decide⟩) := by
  have hs : atomSpan ⟨3120,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3120,by decide⟩ = (⟨28340852491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3120,by decide⟩ = (⟨131209083,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3120_0_0j0
  · exact n3120_0_0j1
  · exact n3120_0_0j2
  · exact n3120_0_0j3
  · exact n3120_0_0j4
  · exact n3120_0_0j5
  · exact n3120_0_0j6
  · exact n3120_0_0j7
  · exact n3120_0_0j8
  · exact n3120_0_0j9
  · exact n3120_0_0j10
private theorem n3121_0_0j0 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t0
private theorem n3121_0_0j1 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t1
private theorem n3121_0_0j2 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t2
private theorem n3121_0_0j3 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t3
private theorem n3121_0_0j5 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t5
private theorem n3121_0_0j6 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3121_0_0v (fun _ => activeSpan125) n3121_0_0t6
private theorem n3121_0_0j7 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t7
private theorem n3121_0_0j8 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t8
private theorem n3121_0_0j9 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3121_0_0v (by simp) n3121_0_0t9
private theorem n3121_0_0j4 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3121_valid endpointValue3122_valid endpointPass3121_4
private theorem n3121_0_0j10 : SpanFeatureComponent (atomOwner ⟨3121,by decide⟩) 125 (⟨131209083,209715200,by decide,by decide⟩ : ℚ) (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3121_valid endpointValue3122_valid endpointPass3121_10
theorem atomReplay3121 : Numerics.SpanFeatureBounds (atomOwner ⟨3121,by decide⟩) (atomSpan ⟨3121,by decide⟩) (atomLeft ⟨3121,by decide⟩) (atomRight ⟨3121,by decide⟩) := by
  have hs : atomSpan ⟨3121,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3121,by decide⟩ = (⟨131209083,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3121,by decide⟩ = (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3121_0_0j0
  · exact n3121_0_0j1
  · exact n3121_0_0j2
  · exact n3121_0_0j3
  · exact n3121_0_0j4
  · exact n3121_0_0j5
  · exact n3121_0_0j6
  · exact n3121_0_0j7
  · exact n3121_0_0j8
  · exact n3121_0_0j9
  · exact n3121_0_0j10
private theorem n3122_0_0j0 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t0
private theorem n3122_0_0j1 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t1
private theorem n3122_0_0j2 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t2
private theorem n3122_0_0j3 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t3
private theorem n3122_0_0j5 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t5
private theorem n3122_0_0j6 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3122_0_0v (fun _ => activeSpan125) n3122_0_0t6
private theorem n3122_0_0j7 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t7
private theorem n3122_0_0j8 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t8
private theorem n3122_0_0j9 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3122_0_0v (by simp) n3122_0_0t9
private theorem n3122_0_0j4 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3122_valid endpointValue3123_valid endpointPass3122_4
private theorem n3122_0_0j10 : SpanFeatureComponent (atomOwner ⟨3122,by decide⟩) 125 (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) (⟨6919381,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3122_valid endpointValue3123_valid endpointPass3122_10
theorem atomReplay3122 : Numerics.SpanFeatureBounds (atomOwner ⟨3122,by decide⟩) (atomSpan ⟨3122,by decide⟩) (atomLeft ⟨3122,by decide⟩) (atomRight ⟨3122,by decide⟩) := by
  have hs : atomSpan ⟨3122,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3122,by decide⟩ = (⟨1133658905,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3122,by decide⟩ = (⟨6919381,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3122_0_0j0
  · exact n3122_0_0j1
  · exact n3122_0_0j2
  · exact n3122_0_0j3
  · exact n3122_0_0j4
  · exact n3122_0_0j5
  · exact n3122_0_0j6
  · exact n3122_0_0j7
  · exact n3122_0_0j8
  · exact n3122_0_0j9
  · exact n3122_0_0j10
private theorem n3123_0_0j0 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t0
private theorem n3123_0_0j1 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t1
private theorem n3123_0_0j2 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t2
private theorem n3123_0_0j3 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t3
private theorem n3123_0_0j5 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t5
private theorem n3123_0_0j6 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3123_0_0v (fun _ => activeSpan125) n3123_0_0t6
private theorem n3123_0_0j7 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t7
private theorem n3123_0_0j8 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t8
private theorem n3123_0_0j9 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3123_0_0v (by simp) n3123_0_0t9
private theorem n3123_0_0j4 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3123_valid endpointValue3124_valid endpointPass3123_4
private theorem n3123_0_0j10 : SpanFeatureComponent (atomOwner ⟨3123,by decide⟩) 125 (⟨6919381,11059200,by decide,by decide⟩ : ℚ) (⟨41988293,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3123_valid endpointValue3124_valid endpointPass3123_10
theorem atomReplay3123 : Numerics.SpanFeatureBounds (atomOwner ⟨3123,by decide⟩) (atomSpan ⟨3123,by decide⟩) (atomLeft ⟨3123,by decide⟩) (atomRight ⟨3123,by decide⟩) := by
  have hs : atomSpan ⟨3123,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3123,by decide⟩ = (⟨6919381,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3123,by decide⟩ = (⟨41988293,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3123_0_0j0
  · exact n3123_0_0j1
  · exact n3123_0_0j2
  · exact n3123_0_0j3
  · exact n3123_0_0j4
  · exact n3123_0_0j5
  · exact n3123_0_0j6
  · exact n3123_0_0j7
  · exact n3123_0_0j8
  · exact n3123_0_0j9
  · exact n3123_0_0j10
private theorem n3124_0_0j0 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t0
private theorem n3124_0_0j1 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t1
private theorem n3124_0_0j2 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t2
private theorem n3124_0_0j3 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t3
private theorem n3124_0_0j5 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t5
private theorem n3124_0_0j6 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3124_0_0v (fun _ => activeSpan125) n3124_0_0t6
private theorem n3124_0_0j7 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t7
private theorem n3124_0_0j8 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t8
private theorem n3124_0_0j9 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3124_0_0v (by simp) n3124_0_0t9
private theorem n3124_0_0j4 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3124_valid endpointValue3125_valid endpointPass3124_4
private theorem n3124_0_0j10 : SpanFeatureComponent (atomOwner ⟨3124,by decide⟩) 125 (⟨41988293,67108864,by decide,by decide⟩ : ℚ) (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3124_valid endpointValue3125_valid endpointPass3124_10
theorem atomReplay3124 : Numerics.SpanFeatureBounds (atomOwner ⟨3124,by decide⟩) (atomSpan ⟨3124,by decide⟩) (atomLeft ⟨3124,by decide⟩) (atomRight ⟨3124,by decide⟩) := by
  have hs : atomSpan ⟨3124,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3124,by decide⟩ = (⟨41988293,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3124,by decide⟩ = (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3124_0_0j0
  · exact n3124_0_0j1
  · exact n3124_0_0j2
  · exact n3124_0_0j3
  · exact n3124_0_0j4
  · exact n3124_0_0j5
  · exact n3124_0_0j6
  · exact n3124_0_0j7
  · exact n3124_0_0j8
  · exact n3124_0_0j9
  · exact n3124_0_0j10
private theorem n3125_0_0j0 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t0
private theorem n3125_0_0j1 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t1
private theorem n3125_0_0j2 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t2
private theorem n3125_0_0j3 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t3
private theorem n3125_0_0j5 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t5
private theorem n3125_0_0j6 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3125_0_0v (fun _ => activeSpan125) n3125_0_0t6
private theorem n3125_0_0j7 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t7
private theorem n3125_0_0j8 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t8
private theorem n3125_0_0j9 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3125_0_0v (by simp) n3125_0_0t9
private theorem n3125_0_0j4 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3125_valid endpointValue3126_valid endpointPass3125_4
private theorem n3125_0_0j10 : SpanFeatureComponent (atomOwner ⟨3125,by decide⟩) 125 (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3125_valid endpointValue3126_valid endpointPass3125_10
theorem atomReplay3125 : Numerics.SpanFeatureBounds (atomOwner ⟨3125,by decide⟩) (atomSpan ⟨3125,by decide⟩) (atomLeft ⟨3125,by decide⟩) (atomRight ⟨3125,by decide⟩) := by
  have hs : atomSpan ⟨3125,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3125,by decide⟩ = (⟨3542801527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3125,by decide⟩ = (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3125_0_0j0
  · exact n3125_0_0j1
  · exact n3125_0_0j2
  · exact n3125_0_0j3
  · exact n3125_0_0j4
  · exact n3125_0_0j5
  · exact n3125_0_0j6
  · exact n3125_0_0j7
  · exact n3125_0_0j8
  · exact n3125_0_0j9
  · exact n3125_0_0j10
private theorem n3126_0_0j0 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t0
private theorem n3126_0_0j1 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t1
private theorem n3126_0_0j2 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t2
private theorem n3126_0_0j3 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t3
private theorem n3126_0_0j5 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t5
private theorem n3126_0_0j6 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3126_0_0v (fun _ => activeSpan125) n3126_0_0t6
private theorem n3126_0_0j7 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t7
private theorem n3126_0_0j8 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t8
private theorem n3126_0_0j9 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3126_0_0v (by simp) n3126_0_0t9
private theorem n3126_0_0j4 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3126_valid endpointValue3127_valid endpointPass3126_4
private theorem n3126_0_0j10 : SpanFeatureComponent (atomOwner ⟨3126,by decide⟩) 125 (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) (⟨656089,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3126_valid endpointValue3127_valid endpointPass3126_10
theorem atomReplay3126 : Numerics.SpanFeatureBounds (atomOwner ⟨3126,by decide⟩) (atomSpan ⟨3126,by decide⟩) (atomLeft ⟨3126,by decide⟩) (atomRight ⟨3126,by decide⟩) := by
  have hs : atomSpan ⟨3126,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3126,by decide⟩ = (⟨28342727893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3126,by decide⟩ = (⟨656089,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3126_0_0j0
  · exact n3126_0_0j1
  · exact n3126_0_0j2
  · exact n3126_0_0j3
  · exact n3126_0_0j4
  · exact n3126_0_0j5
  · exact n3126_0_0j6
  · exact n3126_0_0j7
  · exact n3126_0_0j8
  · exact n3126_0_0j9
  · exact n3126_0_0j10
private theorem n3127_0_0j0 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t0
private theorem n3127_0_0j1 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t1
private theorem n3127_0_0j2 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t2
private theorem n3127_0_0j3 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t3
private theorem n3127_0_0j5 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t5
private theorem n3127_0_0j6 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3127_0_0v (fun _ => activeSpan125) n3127_0_0t6
private theorem n3127_0_0j7 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t7
private theorem n3127_0_0j8 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t8
private theorem n3127_0_0j9 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3127_0_0v (by simp) n3127_0_0t9
private theorem n3127_0_0j4 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3127_valid endpointValue3128_valid endpointPass3127_4
private theorem n3127_0_0j10 : SpanFeatureComponent (atomOwner ⟨3127,by decide⟩) 125 (⟨656089,1048576,by decide,by decide⟩ : ℚ) (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3127_valid endpointValue3128_valid endpointPass3127_10
theorem atomReplay3127 : Numerics.SpanFeatureBounds (atomOwner ⟨3127,by decide⟩) (atomSpan ⟨3127,by decide⟩) (atomLeft ⟨3127,by decide⟩) (atomRight ⟨3127,by decide⟩) := by
  have hs : atomSpan ⟨3127,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3127,by decide⟩ = (⟨656089,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3127,by decide⟩ = (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3127_0_0j0
  · exact n3127_0_0j1
  · exact n3127_0_0j2
  · exact n3127_0_0j3
  · exact n3127_0_0j4
  · exact n3127_0_0j5
  · exact n3127_0_0j6
  · exact n3127_0_0j7
  · exact n3127_0_0j8
  · exact n3127_0_0j9
  · exact n3127_0_0j10
private theorem n3128_0_0j0 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t0
private theorem n3128_0_0j1 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t1
private theorem n3128_0_0j2 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t2
private theorem n3128_0_0j3 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t3
private theorem n3128_0_0j5 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t5
private theorem n3128_0_0j6 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3128_0_0v (fun _ => activeSpan125) n3128_0_0t6
private theorem n3128_0_0j7 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t7
private theorem n3128_0_0j8 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t8
private theorem n3128_0_0j9 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3128_0_0v (by simp) n3128_0_0t9
private theorem n3128_0_0j4 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3128_valid endpointValue3129_valid endpointPass3128_4
private theorem n3128_0_0j10 : SpanFeatureComponent (atomOwner ⟨3128,by decide⟩) 125 (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3128_valid endpointValue3129_valid endpointPass3128_10
theorem atomReplay3128 : Numerics.SpanFeatureBounds (atomOwner ⟨3128,by decide⟩) (atomSpan ⟨3128,by decide⟩) (atomLeft ⟨3128,by decide⟩) (atomRight ⟨3128,by decide⟩) := by
  have hs : atomSpan ⟨3128,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3128,by decide⟩ = (⟨28343362931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3128,by decide⟩ = (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3128_0_0j0
  · exact n3128_0_0j1
  · exact n3128_0_0j2
  · exact n3128_0_0j3
  · exact n3128_0_0j4
  · exact n3128_0_0j5
  · exact n3128_0_0j6
  · exact n3128_0_0j7
  · exact n3128_0_0j8
  · exact n3128_0_0j9
  · exact n3128_0_0j10
private theorem n3129_0_0j0 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t0
private theorem n3129_0_0j1 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t1
private theorem n3129_0_0j2 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t2
private theorem n3129_0_0j3 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t3
private theorem n3129_0_0j5 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t5
private theorem n3129_0_0j6 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3129_0_0v (fun _ => activeSpan125) n3129_0_0t6
private theorem n3129_0_0j7 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t7
private theorem n3129_0_0j8 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t8
private theorem n3129_0_0j9 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3129_0_0v (by simp) n3129_0_0t9
private theorem n3129_0_0j4 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3129_valid endpointValue3130_valid endpointPass3129_4
private theorem n3129_0_0j10 : SpanFeatureComponent (atomOwner ⟨3129,by decide⟩) 125 (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3129_valid endpointValue3130_valid endpointPass3129_10
theorem atomReplay3129 : Numerics.SpanFeatureBounds (atomOwner ⟨3129,by decide⟩) (atomSpan ⟨3129,by decide⟩) (atomLeft ⟨3129,by decide⟩) (atomRight ⟨3129,by decide⟩) := by
  have hs : atomSpan ⟨3129,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3129,by decide⟩ = (⟨708592057,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3129,by decide⟩ = (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3129_0_0j0
  · exact n3129_0_0j1
  · exact n3129_0_0j2
  · exact n3129_0_0j3
  · exact n3129_0_0j4
  · exact n3129_0_0j5
  · exact n3129_0_0j6
  · exact n3129_0_0j7
  · exact n3129_0_0j8
  · exact n3129_0_0j9
  · exact n3129_0_0j10
private theorem n3130_0_0j0 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t0
private theorem n3130_0_0j1 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t1
private theorem n3130_0_0j2 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t2
private theorem n3130_0_0j3 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t3
private theorem n3130_0_0j5 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t5
private theorem n3130_0_0j6 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3130_0_0v (fun _ => activeSpan125) n3130_0_0t6
private theorem n3130_0_0j7 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t7
private theorem n3130_0_0j8 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t8
private theorem n3130_0_0j9 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3130_0_0v (by simp) n3130_0_0t9
private theorem n3130_0_0j4 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3130_valid endpointValue3131_valid endpointPass3130_4
private theorem n3130_0_0j10 : SpanFeatureComponent (atomOwner ⟨3130,by decide⟩) 125 (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) (⟨55360009,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3130_valid endpointValue3131_valid endpointPass3130_10
theorem atomReplay3130 : Numerics.SpanFeatureBounds (atomOwner ⟨3130,by decide⟩) (atomSpan ⟨3130,by decide⟩) (atomLeft ⟨3130,by decide⟩) (atomRight ⟨3130,by decide⟩) := by
  have hs : atomSpan ⟨3130,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3130,by decide⟩ = (⟨1049777883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3130,by decide⟩ = (⟨55360009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3130_0_0j0
  · exact n3130_0_0j1
  · exact n3130_0_0j2
  · exact n3130_0_0j3
  · exact n3130_0_0j4
  · exact n3130_0_0j5
  · exact n3130_0_0j6
  · exact n3130_0_0j7
  · exact n3130_0_0j8
  · exact n3130_0_0j9
  · exact n3130_0_0j10
private theorem n3131_0_0j0 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t0
private theorem n3131_0_0j1 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t1
private theorem n3131_0_0j2 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t2
private theorem n3131_0_0j3 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t3
private theorem n3131_0_0j5 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t5
private theorem n3131_0_0j6 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3131_0_0v (fun _ => activeSpan125) n3131_0_0t6
private theorem n3131_0_0j7 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t7
private theorem n3131_0_0j8 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t8
private theorem n3131_0_0j9 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3131_0_0v (by simp) n3131_0_0t9
private theorem n3131_0_0j4 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3131_valid endpointValue3132_valid endpointPass3131_4
private theorem n3131_0_0j10 : SpanFeatureComponent (atomOwner ⟨3131,by decide⟩) 125 (⟨55360009,88473600,by decide,by decide⟩ : ℚ) (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3131_valid endpointValue3132_valid endpointPass3131_10
theorem atomReplay3131 : Numerics.SpanFeatureBounds (atomOwner ⟨3131,by decide⟩) (atomSpan ⟨3131,by decide⟩) (atomLeft ⟨3131,by decide⟩) (atomRight ⟨3131,by decide⟩) := by
  have hs : atomSpan ⟨3131,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3131,by decide⟩ = (⟨55360009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3131,by decide⟩ = (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3131_0_0j0
  · exact n3131_0_0j1
  · exact n3131_0_0j2
  · exact n3131_0_0j3
  · exact n3131_0_0j4
  · exact n3131_0_0j5
  · exact n3131_0_0j6
  · exact n3131_0_0j7
  · exact n3131_0_0j8
  · exact n3131_0_0j9
  · exact n3131_0_0j10
private theorem n3132_0_0j0 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t0
private theorem n3132_0_0j1 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t1
private theorem n3132_0_0j2 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t2
private theorem n3132_0_0j3 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t3
private theorem n3132_0_0j5 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t5
private theorem n3132_0_0j6 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3132_0_0v (fun _ => activeSpan125) n3132_0_0t6
private theorem n3132_0_0j7 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t7
private theorem n3132_0_0j8 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t8
private theorem n3132_0_0j9 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3132_0_0v (by simp) n3132_0_0t9
private theorem n3132_0_0j4 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3132_valid endpointValue3133_valid endpointPass3132_4
private theorem n3132_0_0j10 : SpanFeatureComponent (atomOwner ⟨3132,by decide⟩) 125 (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) (⟨131226721,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3132_valid endpointValue3133_valid endpointPass3132_10
theorem atomReplay3132 : Numerics.SpanFeatureBounds (atomOwner ⟨3132,by decide⟩) (atomSpan ⟨3132,by decide⟩) (atomLeft ⟨3132,by decide⟩) (atomRight ⟨3132,by decide⟩) := by
  have hs : atomSpan ⟨3132,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3132,by decide⟩ = (⟨1133785903,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3132,by decide⟩ = (⟨131226721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3132_0_0j0
  · exact n3132_0_0j1
  · exact n3132_0_0j2
  · exact n3132_0_0j3
  · exact n3132_0_0j4
  · exact n3132_0_0j5
  · exact n3132_0_0j6
  · exact n3132_0_0j7
  · exact n3132_0_0j8
  · exact n3132_0_0j9
  · exact n3132_0_0j10
private theorem n3133_0_0j0 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t0
private theorem n3133_0_0j1 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t1
private theorem n3133_0_0j2 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t2
private theorem n3133_0_0j3 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t3
private theorem n3133_0_0j5 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t5
private theorem n3133_0_0j6 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3133_0_0v (fun _ => activeSpan125) n3133_0_0t6
private theorem n3133_0_0j7 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t7
private theorem n3133_0_0j8 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t8
private theorem n3133_0_0j9 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3133_0_0v (by simp) n3133_0_0t9
private theorem n3133_0_0j4 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3133_valid endpointValue3134_valid endpointPass3133_4
private theorem n3133_0_0j10 : SpanFeatureComponent (atomOwner ⟨3133,by decide⟩) 125 (⟨131226721,209715200,by decide,by decide⟩ : ℚ) (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3133_valid endpointValue3134_valid endpointPass3133_10
theorem atomReplay3133 : Numerics.SpanFeatureBounds (atomOwner ⟨3133,by decide⟩) (atomSpan ⟨3133,by decide⟩) (atomLeft ⟨3133,by decide⟩) (atomRight ⟨3133,by decide⟩) := by
  have hs : atomSpan ⟨3133,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3133,by decide⟩ = (⟨131226721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3133,by decide⟩ = (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3133_0_0j0
  · exact n3133_0_0j1
  · exact n3133_0_0j2
  · exact n3133_0_0j3
  · exact n3133_0_0j4
  · exact n3133_0_0j5
  · exact n3133_0_0j6
  · exact n3133_0_0j7
  · exact n3133_0_0j8
  · exact n3133_0_0j9
  · exact n3133_0_0j10
private theorem n3134_0_0j0 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t0
private theorem n3134_0_0j1 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t1
private theorem n3134_0_0j2 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t2
private theorem n3134_0_0j3 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t3
private theorem n3134_0_0j5 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t5
private theorem n3134_0_0j6 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3134_0_0v (fun _ => activeSpan125) n3134_0_0t6
private theorem n3134_0_0j7 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t7
private theorem n3134_0_0j8 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t8
private theorem n3134_0_0j9 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3134_0_0v (by simp) n3134_0_0t9
private theorem n3134_0_0j4 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3134_valid endpointValue3135_valid endpointPass3134_4
private theorem n3134_0_0j10 : SpanFeatureComponent (atomOwner ⟨3134,by decide⟩) 125 (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) (⟨442900369,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3134_valid endpointValue3135_valid endpointPass3134_10
theorem atomReplay3134 : Numerics.SpanFeatureBounds (atomOwner ⟨3134,by decide⟩) (atomSpan ⟨3134,by decide⟩) (atomLeft ⟨3134,by decide⟩) (atomRight ⟨3134,by decide⟩) := by
  have hs : atomSpan ⟨3134,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3134,by decide⟩ = (⟨5669059417,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3134,by decide⟩ = (⟨442900369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3134_0_0j0
  · exact n3134_0_0j1
  · exact n3134_0_0j2
  · exact n3134_0_0j3
  · exact n3134_0_0j4
  · exact n3134_0_0j5
  · exact n3134_0_0j6
  · exact n3134_0_0j7
  · exact n3134_0_0j8
  · exact n3134_0_0j9
  · exact n3134_0_0j10
private theorem n3135_0_0j0 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t0
private theorem n3135_0_0j1 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t1
private theorem n3135_0_0j2 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t2
private theorem n3135_0_0j3 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t3
private theorem n3135_0_0j5 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t5
private theorem n3135_0_0j6 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3135_0_0v (fun _ => activeSpan125) n3135_0_0t6
private theorem n3135_0_0j7 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t7
private theorem n3135_0_0j8 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t8
private theorem n3135_0_0j9 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3135_0_0v (by simp) n3135_0_0t9
private theorem n3135_0_0j4 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3135_valid endpointValue3136_valid endpointPass3135_4
private theorem n3135_0_0j10 : SpanFeatureComponent (atomOwner ⟨3135,by decide⟩) 125 (⟨442900369,707788800,by decide,by decide⟩ : ℚ) (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3135_valid endpointValue3136_valid endpointPass3135_10
theorem atomReplay3135 : Numerics.SpanFeatureBounds (atomOwner ⟨3135,by decide⟩) (atomSpan ⟨3135,by decide⟩) (atomLeft ⟨3135,by decide⟩) (atomRight ⟨3135,by decide⟩) := by
  have hs : atomSpan ⟨3135,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3135,by decide⟩ = (⟨442900369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3135,by decide⟩ = (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3135_0_0j0
  · exact n3135_0_0j1
  · exact n3135_0_0j2
  · exact n3135_0_0j3
  · exact n3135_0_0j4
  · exact n3135_0_0j5
  · exact n3135_0_0j6
  · exact n3135_0_0j7
  · exact n3135_0_0j8
  · exact n3135_0_0j9
  · exact n3135_0_0j10

theorem replayPart97 : CoversIndices AtomReplayed 3104 3136 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3104 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3104
  · intro h
    exact atomReplay3105
  · intro h
    exact atomReplay3106
  · intro h
    exact atomReplay3107
  · intro h
    exact atomReplay3108
  · intro h
    exact atomReplay3109
  · intro h
    exact atomReplay3110
  · intro h
    exact atomReplay3111
  · intro h
    exact atomReplay3112
  · intro h
    exact atomReplay3113
  · intro h
    exact atomReplay3114
  · intro h
    exact atomReplay3115
  · intro h
    exact atomReplay3116
  · intro h
    exact atomReplay3117
  · intro h
    exact atomReplay3118
  · intro h
    exact atomReplay3119
  · intro h
    exact atomReplay3120
  · intro h
    exact atomReplay3121
  · intro h
    exact atomReplay3122
  · intro h
    exact atomReplay3123
  · intro h
    exact atomReplay3124
  · intro h
    exact atomReplay3125
  · intro h
    exact atomReplay3126
  · intro h
    exact atomReplay3127
  · intro h
    exact atomReplay3128
  · intro h
    exact atomReplay3129
  · intro h
    exact atomReplay3130
  · intro h
    exact atomReplay3131
  · intro h
    exact atomReplay3132
  · intro h
    exact atomReplay3133
  · intro h
    exact atomReplay3134
  · intro h
    exact atomReplay3135
end Frankl.CertificateFeature
