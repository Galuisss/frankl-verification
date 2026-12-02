import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part054
import Frankl.CertificateFeatureReplay.Part052
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1728_0_0j0 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t0
private theorem n1728_0_0j1 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t1
private theorem n1728_0_0j2 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t2
private theorem n1728_0_0j3 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t3
private theorem n1728_0_0j5 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t5
private theorem n1728_0_0j6 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1728_0_0v (fun _ => activeSpan122) n1728_0_0t6
private theorem n1728_0_0j7 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t7
private theorem n1728_0_0j8 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t8
private theorem n1728_0_0j9 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1728_0_0v (by simp) n1728_0_0t9
private theorem n1728_0_0j4 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1728_valid endpointValue1729_valid endpointPass1728_4
private theorem n1728_0_0j10 : SpanFeatureComponent (atomOwner ⟨1728,by decide⟩) 122 (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1728_valid endpointValue1729_valid endpointPass1728_10
theorem atomReplay1728 : Numerics.SpanFeatureBounds (atomOwner ⟨1728,by decide⟩) (atomSpan ⟨1728,by decide⟩) (atomLeft ⟨1728,by decide⟩) (atomRight ⟨1728,by decide⟩) := by
  have hs : atomSpan ⟨1728,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1728,by decide⟩ = (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1728,by decide⟩ = (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1728_0_0j0
  · exact n1728_0_0j1
  · exact n1728_0_0j2
  · exact n1728_0_0j3
  · exact n1728_0_0j4
  · exact n1728_0_0j5
  · exact n1728_0_0j6
  · exact n1728_0_0j7
  · exact n1728_0_0j8
  · exact n1728_0_0j9
  · exact n1728_0_0j10
private theorem n1729_0_0j0 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t0
private theorem n1729_0_0j1 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t1
private theorem n1729_0_0j2 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t2
private theorem n1729_0_0j3 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t3
private theorem n1729_0_0j5 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t5
private theorem n1729_0_0j6 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1729_0_0v (fun _ => activeSpan122) n1729_0_0t6
private theorem n1729_0_0j7 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t7
private theorem n1729_0_0j8 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t8
private theorem n1729_0_0j9 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1729_0_0v (by simp) n1729_0_0t9
private theorem n1729_0_0j4 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1729_valid endpointValue1730_valid endpointPass1729_4
private theorem n1729_0_0j10 : SpanFeatureComponent (atomOwner ⟨1729,by decide⟩) 122 (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) (⟨16103631,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1729_valid endpointValue1730_valid endpointPass1729_10
theorem atomReplay1729 : Numerics.SpanFeatureBounds (atomOwner ⟨1729,by decide⟩) (atomSpan ⟨1729,by decide⟩) (atomLeft ⟨1729,by decide⟩) (atomRight ⟨1729,by decide⟩) := by
  have hs : atomSpan ⟨1729,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1729,by decide⟩ = (⟨27826756237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1729,by decide⟩ = (⟨16103631,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1729_0_0j0
  · exact n1729_0_0j1
  · exact n1729_0_0j2
  · exact n1729_0_0j3
  · exact n1729_0_0j4
  · exact n1729_0_0j5
  · exact n1729_0_0j6
  · exact n1729_0_0j7
  · exact n1729_0_0j8
  · exact n1729_0_0j9
  · exact n1729_0_0j10
private theorem n1730_0_0j0 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t0
private theorem n1730_0_0j1 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t1
private theorem n1730_0_0j2 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t2
private theorem n1730_0_0j3 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t3
private theorem n1730_0_0j5 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t5
private theorem n1730_0_0j6 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1730_0_0v (fun _ => activeSpan122) n1730_0_0t6
private theorem n1730_0_0j7 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t7
private theorem n1730_0_0j8 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t8
private theorem n1730_0_0j9 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1730_0_0v (by simp) n1730_0_0t9
private theorem n1730_0_0j4 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1730_valid endpointValue1731_valid endpointPass1730_4
private theorem n1730_0_0j10 : SpanFeatureComponent (atomOwner ⟨1730,by decide⟩) 122 (⟨16103631,26214400,by decide,by decide⟩ : ℚ) (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1730_valid endpointValue1731_valid endpointPass1730_10
theorem atomReplay1730 : Numerics.SpanFeatureBounds (atomOwner ⟨1730,by decide⟩) (atomSpan ⟨1730,by decide⟩) (atomLeft ⟨1730,by decide⟩) (atomRight ⟨1730,by decide⟩) := by
  have hs : atomSpan ⟨1730,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1730,by decide⟩ = (⟨16103631,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1730,by decide⟩ = (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1730_0_0j0
  · exact n1730_0_0j1
  · exact n1730_0_0j2
  · exact n1730_0_0j3
  · exact n1730_0_0j4
  · exact n1730_0_0j5
  · exact n1730_0_0j6
  · exact n1730_0_0j7
  · exact n1730_0_0j8
  · exact n1730_0_0j9
  · exact n1730_0_0j10
private theorem n1731_0_0j0 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t0
private theorem n1731_0_0j1 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t1
private theorem n1731_0_0j2 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t2
private theorem n1731_0_0j3 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t3
private theorem n1731_0_0j5 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t5
private theorem n1731_0_0j6 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1731_0_0v (fun _ => activeSpan122) n1731_0_0t6
private theorem n1731_0_0j7 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t7
private theorem n1731_0_0j8 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t8
private theorem n1731_0_0j9 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1731_0_0v (by simp) n1731_0_0t9
private theorem n1731_0_0j4 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1731_valid endpointValue1732_valid endpointPass1731_4
private theorem n1731_0_0j10 : SpanFeatureComponent (atomOwner ⟨1731,by decide⟩) 122 (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1731_valid endpointValue1732_valid endpointPass1731_10
theorem atomReplay1731 : Numerics.SpanFeatureBounds (atomOwner ⟨1731,by decide⟩) (atomSpan ⟨1731,by decide⟩) (atomLeft ⟨1731,by decide⟩) (atomRight ⟨1731,by decide⟩) := by
  have hs : atomSpan ⟨1731,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1731,by decide⟩ = (⟨1113095651,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1731,by decide⟩ = (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1731_0_0j0
  · exact n1731_0_0j1
  · exact n1731_0_0j2
  · exact n1731_0_0j3
  · exact n1731_0_0j4
  · exact n1731_0_0j5
  · exact n1731_0_0j6
  · exact n1731_0_0j7
  · exact n1731_0_0j8
  · exact n1731_0_0j9
  · exact n1731_0_0j10
private theorem n1732_0_0j0 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t0
private theorem n1732_0_0j1 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t1
private theorem n1732_0_0j2 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t2
private theorem n1732_0_0j3 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t3
private theorem n1732_0_0j5 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t5
private theorem n1732_0_0j6 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1732_0_0v (fun _ => activeSpan122) n1732_0_0t6
private theorem n1732_0_0j7 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t7
private theorem n1732_0_0j8 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t8
private theorem n1732_0_0j9 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1732_0_0v (by simp) n1732_0_0t9
private theorem n1732_0_0j4 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1732_valid endpointValue1733_valid endpointPass1732_4
private theorem n1732_0_0j10 : SpanFeatureComponent (atomOwner ⟨1732,by decide⟩) 122 (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1732_valid endpointValue1733_valid endpointPass1732_10
theorem atomReplay1732 : Numerics.SpanFeatureBounds (atomOwner ⟨1732,by decide⟩) (atomSpan ⟨1732,by decide⟩) (atomLeft ⟨1732,by decide⟩) (atomRight ⟨1732,by decide⟩) := by
  have hs : atomSpan ⟨1732,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1732,by decide⟩ = (⟨3478463369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1732,by decide⟩ = (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1732_0_0j0
  · exact n1732_0_0j1
  · exact n1732_0_0j2
  · exact n1732_0_0j3
  · exact n1732_0_0j4
  · exact n1732_0_0j5
  · exact n1732_0_0j6
  · exact n1732_0_0j7
  · exact n1732_0_0j8
  · exact n1732_0_0j9
  · exact n1732_0_0j10
private theorem n1733_0_0j0 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t0
private theorem n1733_0_0j1 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t1
private theorem n1733_0_0j2 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t2
private theorem n1733_0_0j3 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t3
private theorem n1733_0_0j5 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t5
private theorem n1733_0_0j6 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1733_0_0v (fun _ => activeSpan122) n1733_0_0t6
private theorem n1733_0_0j7 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t7
private theorem n1733_0_0j8 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t8
private theorem n1733_0_0j9 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1733_0_0v (by simp) n1733_0_0t9
private theorem n1733_0_0j4 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1733_valid endpointValue1734_valid endpointPass1733_4
private theorem n1733_0_0j10 : SpanFeatureComponent (atomOwner ⟨1733,by decide⟩) 122 (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) (⟨6794027,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1733_valid endpointValue1734_valid endpointPass1733_10
theorem atomReplay1733 : Numerics.SpanFeatureBounds (atomOwner ⟨1733,by decide⟩) (atomSpan ⟨1733,by decide⟩) (atomLeft ⟨1733,by decide⟩) (atomRight ⟨1733,by decide⟩) := by
  have hs : atomSpan ⟨1733,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1733,by decide⟩ = (⟨1030667459,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1733,by decide⟩ = (⟨6794027,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1733_0_0j0
  · exact n1733_0_0j1
  · exact n1733_0_0j2
  · exact n1733_0_0j3
  · exact n1733_0_0j4
  · exact n1733_0_0j5
  · exact n1733_0_0j6
  · exact n1733_0_0j7
  · exact n1733_0_0j8
  · exact n1733_0_0j9
  · exact n1733_0_0j10
private theorem n1734_0_0j0 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t0
private theorem n1734_0_0j1 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t1
private theorem n1734_0_0j2 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t2
private theorem n1734_0_0j3 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t3
private theorem n1734_0_0j5 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t5
private theorem n1734_0_0j6 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1734_0_0v (fun _ => activeSpan122) n1734_0_0t6
private theorem n1734_0_0j7 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t7
private theorem n1734_0_0j8 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t8
private theorem n1734_0_0j9 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1734_0_0v (by simp) n1734_0_0t9
private theorem n1734_0_0j4 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1734_valid endpointValue1735_valid endpointPass1734_4
private theorem n1734_0_0j10 : SpanFeatureComponent (atomOwner ⟨1734,by decide⟩) 122 (⟨6794027,11059200,by decide,by decide⟩ : ℚ) (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1734_valid endpointValue1735_valid endpointPass1734_10
theorem atomReplay1734 : Numerics.SpanFeatureBounds (atomOwner ⟨1734,by decide⟩) (atomSpan ⟨1734,by decide⟩) (atomLeft ⟨1734,by decide⟩) (atomRight ⟨1734,by decide⟩) := by
  have hs : atomSpan ⟨1734,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1734,by decide⟩ = (⟨6794027,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1734,by decide⟩ = (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1734_0_0j0
  · exact n1734_0_0j1
  · exact n1734_0_0j2
  · exact n1734_0_0j3
  · exact n1734_0_0j4
  · exact n1734_0_0j5
  · exact n1734_0_0j6
  · exact n1734_0_0j7
  · exact n1734_0_0j8
  · exact n1734_0_0j9
  · exact n1734_0_0j10
private theorem n1735_0_0j0 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t0
private theorem n1735_0_0j1 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t1
private theorem n1735_0_0j2 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t2
private theorem n1735_0_0j3 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t3
private theorem n1735_0_0j5 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t5
private theorem n1735_0_0j6 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1735_0_0v (fun _ => activeSpan122) n1735_0_0t6
private theorem n1735_0_0j7 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t7
private theorem n1735_0_0j8 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t8
private theorem n1735_0_0j9 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1735_0_0v (by simp) n1735_0_0t9
private theorem n1735_0_0j4 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1735_valid endpointValue1736_valid endpointPass1735_4
private theorem n1735_0_0j10 : SpanFeatureComponent (atomOwner ⟨1735,by decide⟩) 122 (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) (⟨25767553,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1735_valid endpointValue1736_valid endpointPass1735_10
theorem atomReplay1735 : Numerics.SpanFeatureBounds (atomOwner ⟨1735,by decide⟩) (atomSpan ⟨1735,by decide⟩) (atomLeft ⟨1735,by decide⟩) (atomRight ⟨1735,by decide⟩) := by
  have hs : atomSpan ⟨1735,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1735,by decide⟩ = (⟨27828646543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1735,by decide⟩ = (⟨25767553,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1735_0_0j0
  · exact n1735_0_0j1
  · exact n1735_0_0j2
  · exact n1735_0_0j3
  · exact n1735_0_0j4
  · exact n1735_0_0j5
  · exact n1735_0_0j6
  · exact n1735_0_0j7
  · exact n1735_0_0j8
  · exact n1735_0_0j9
  · exact n1735_0_0j10
private theorem n1736_0_0j0 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t0
private theorem n1736_0_0j1 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t1
private theorem n1736_0_0j2 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t2
private theorem n1736_0_0j3 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t3
private theorem n1736_0_0j5 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t5
private theorem n1736_0_0j6 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1736_0_0v (fun _ => activeSpan122) n1736_0_0t6
private theorem n1736_0_0j7 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t7
private theorem n1736_0_0j8 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t8
private theorem n1736_0_0j9 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1736_0_0v (by simp) n1736_0_0t9
private theorem n1736_0_0j4 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1736_valid endpointValue1737_valid endpointPass1736_4
private theorem n1736_0_0j10 : SpanFeatureComponent (atomOwner ⟨1736,by decide⟩) 122 (⟨25767553,41943040,by decide,by decide⟩ : ℚ) (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1736_valid endpointValue1737_valid endpointPass1736_10
theorem atomReplay1736 : Numerics.SpanFeatureBounds (atomOwner ⟨1736,by decide⟩) (atomSpan ⟨1736,by decide⟩) (atomLeft ⟨1736,by decide⟩) (atomRight ⟨1736,by decide⟩) := by
  have hs : atomSpan ⟨1736,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1736,by decide⟩ = (⟨25767553,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1736,by decide⟩ = (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1736_0_0j0
  · exact n1736_0_0j1
  · exact n1736_0_0j2
  · exact n1736_0_0j3
  · exact n1736_0_0j4
  · exact n1736_0_0j5
  · exact n1736_0_0j6
  · exact n1736_0_0j7
  · exact n1736_0_0j8
  · exact n1736_0_0j9
  · exact n1736_0_0j10
private theorem n1737_0_0j0 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t0
private theorem n1737_0_0j1 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t1
private theorem n1737_0_0j2 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t2
private theorem n1737_0_0j3 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t3
private theorem n1737_0_0j5 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t5
private theorem n1737_0_0j6 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1737_0_0v (fun _ => activeSpan122) n1737_0_0t6
private theorem n1737_0_0j7 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t7
private theorem n1737_0_0j8 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t8
private theorem n1737_0_0j9 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1737_0_0v (by simp) n1737_0_0t9
private theorem n1737_0_0j4 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1737_valid endpointValue1738_valid endpointPass1737_4
private theorem n1737_0_0j10 : SpanFeatureComponent (atomOwner ⟨1737,by decide⟩) 122 (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) (⟨434837107,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1737_valid endpointValue1738_valid endpointPass1737_10
theorem atomReplay1737 : Numerics.SpanFeatureBounds (atomOwner ⟨1737,by decide⟩) (atomSpan ⟨1737,by decide⟩) (atomLeft ⟨1737,by decide⟩) (atomRight ⟨1737,by decide⟩) := by
  have hs : atomSpan ⟨1737,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1737,by decide⟩ = (⟨27829266677,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1737,by decide⟩ = (⟨434837107,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1737_0_0j0
  · exact n1737_0_0j1
  · exact n1737_0_0j2
  · exact n1737_0_0j3
  · exact n1737_0_0j4
  · exact n1737_0_0j5
  · exact n1737_0_0j6
  · exact n1737_0_0j7
  · exact n1737_0_0j8
  · exact n1737_0_0j9
  · exact n1737_0_0j10
private theorem n1738_0_0j0 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t0
private theorem n1738_0_0j1 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t1
private theorem n1738_0_0j2 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t2
private theorem n1738_0_0j3 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t3
private theorem n1738_0_0j5 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t5
private theorem n1738_0_0j6 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1738_0_0v (fun _ => activeSpan122) n1738_0_0t6
private theorem n1738_0_0j7 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t7
private theorem n1738_0_0j8 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t8
private theorem n1738_0_0j9 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1738_0_0v (by simp) n1738_0_0t9
private theorem n1738_0_0j4 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1738_valid endpointValue1739_valid endpointPass1738_4
private theorem n1738_0_0j10 : SpanFeatureComponent (atomOwner ⟨1738,by decide⟩) 122 (⟨434837107,707788800,by decide,by decide⟩ : ℚ) (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1738_valid endpointValue1739_valid endpointPass1738_10
theorem atomReplay1738 : Numerics.SpanFeatureBounds (atomOwner ⟨1738,by decide⟩) (atomSpan ⟨1738,by decide⟩) (atomLeft ⟨1738,by decide⟩) (atomRight ⟨1738,by decide⟩) := by
  have hs : atomSpan ⟨1738,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1738,by decide⟩ = (⟨434837107,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1738,by decide⟩ = (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1738_0_0j0
  · exact n1738_0_0j1
  · exact n1738_0_0j2
  · exact n1738_0_0j3
  · exact n1738_0_0j4
  · exact n1738_0_0j5
  · exact n1738_0_0j6
  · exact n1738_0_0j7
  · exact n1738_0_0j8
  · exact n1738_0_0j9
  · exact n1738_0_0j10
private theorem n1739_0_0j0 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t0
private theorem n1739_0_0j1 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t1
private theorem n1739_0_0j2 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t2
private theorem n1739_0_0j3 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t3
private theorem n1739_0_0j5 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t5
private theorem n1739_0_0j6 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1739_0_0v (fun _ => activeSpan122) n1739_0_0t6
private theorem n1739_0_0j7 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t7
private theorem n1739_0_0j8 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t8
private theorem n1739_0_0j9 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1739_0_0v (by simp) n1739_0_0t9
private theorem n1739_0_0j4 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1739_valid endpointValue1740_valid endpointPass1739_4
private theorem n1739_0_0j10 : SpanFeatureComponent (atomOwner ⟨1739,by decide⟩) 122 (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1739_valid endpointValue1740_valid endpointPass1739_10
theorem atomReplay1739 : Numerics.SpanFeatureBounds (atomOwner ⟨1739,by decide⟩) (atomSpan ⟨1739,by decide⟩) (atomLeft ⟨1739,by decide⟩) (atomRight ⟨1739,by decide⟩) := by
  have hs : atomSpan ⟨1739,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1739,by decide⟩ = (⟨1030736361,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1739,by decide⟩ = (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1739_0_0j0
  · exact n1739_0_0j1
  · exact n1739_0_0j2
  · exact n1739_0_0j3
  · exact n1739_0_0j4
  · exact n1739_0_0j5
  · exact n1739_0_0j6
  · exact n1739_0_0j7
  · exact n1739_0_0j8
  · exact n1739_0_0j9
  · exact n1739_0_0j10
private theorem n1740_0_0j0 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t0
private theorem n1740_0_0j1 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t1
private theorem n1740_0_0j2 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t2
private theorem n1740_0_0j3 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t3
private theorem n1740_0_0j5 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t5
private theorem n1740_0_0j6 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1740_0_0v (fun _ => activeSpan122) n1740_0_0t6
private theorem n1740_0_0j7 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t7
private theorem n1740_0_0j8 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t8
private theorem n1740_0_0j9 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1740_0_0v (by simp) n1740_0_0t9
private theorem n1740_0_0j4 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1740_valid endpointValue1741_valid endpointPass1740_4
private theorem n1740_0_0j10 : SpanFeatureComponent (atomOwner ⟨1740,by decide⟩) 122 (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1740_valid endpointValue1741_valid endpointPass1740_10
theorem atomReplay1740 : Numerics.SpanFeatureBounds (atomOwner ⟨1740,by decide⟩) (atomSpan ⟨1740,by decide⟩) (atomLeft ⟨1740,by decide⟩) (atomRight ⟨1740,by decide⟩) := by
  have hs : atomSpan ⟨1740,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1740,by decide⟩ = (⟨3478773421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1740,by decide⟩ = (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1740_0_0j0
  · exact n1740_0_0j1
  · exact n1740_0_0j2
  · exact n1740_0_0j3
  · exact n1740_0_0j4
  · exact n1740_0_0j5
  · exact n1740_0_0j6
  · exact n1740_0_0j7
  · exact n1740_0_0j8
  · exact n1740_0_0j9
  · exact n1740_0_0j10
private theorem n1741_0_0j0 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t0
private theorem n1741_0_0j1 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t1
private theorem n1741_0_0j2 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t2
private theorem n1741_0_0j3 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t3
private theorem n1741_0_0j5 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t5
private theorem n1741_0_0j6 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1741_0_0v (fun _ => activeSpan122) n1741_0_0t6
private theorem n1741_0_0j7 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t7
private theorem n1741_0_0j8 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t8
private theorem n1741_0_0j9 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1741_0_0v (by simp) n1741_0_0t9
private theorem n1741_0_0j4 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1741_valid endpointValue1742_valid endpointPass1741_4
private theorem n1741_0_0j10 : SpanFeatureComponent (atomOwner ⟨1741,by decide⟩) 122 (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) (⟨2013223,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1741_valid endpointValue1742_valid endpointPass1741_10
theorem atomReplay1741 : Numerics.SpanFeatureBounds (atomOwner ⟨1741,by decide⟩) (atomSpan ⟨1741,by decide⟩) (atomLeft ⟨1741,by decide⟩) (atomRight ⟨1741,by decide⟩) := by
  have hs : atomSpan ⟨1741,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1741,by decide⟩ = (⟨5566098341,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1741,by decide⟩ = (⟨2013223,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1741_0_0j0
  · exact n1741_0_0j1
  · exact n1741_0_0j2
  · exact n1741_0_0j3
  · exact n1741_0_0j4
  · exact n1741_0_0j5
  · exact n1741_0_0j6
  · exact n1741_0_0j7
  · exact n1741_0_0j8
  · exact n1741_0_0j9
  · exact n1741_0_0j10
private theorem n1742_0_0j0 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t0
private theorem n1742_0_0j1 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t1
private theorem n1742_0_0j2 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t2
private theorem n1742_0_0j3 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t3
private theorem n1742_0_0j5 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t5
private theorem n1742_0_0j6 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1742_0_0v (fun _ => activeSpan122) n1742_0_0t6
private theorem n1742_0_0j7 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t7
private theorem n1742_0_0j8 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t8
private theorem n1742_0_0j9 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1742_0_0v (by simp) n1742_0_0t9
private theorem n1742_0_0j4 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1742_valid endpointValue1743_valid endpointPass1742_4
private theorem n1742_0_0j10 : SpanFeatureComponent (atomOwner ⟨1742,by decide⟩) 122 (⟨2013223,3276800,by decide,by decide⟩ : ℚ) (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1742_valid endpointValue1743_valid endpointPass1742_10
theorem atomReplay1742 : Numerics.SpanFeatureBounds (atomOwner ⟨1742,by decide⟩) (atomSpan ⟨1742,by decide⟩) (atomLeft ⟨1742,by decide⟩) (atomRight ⟨1742,by decide⟩) := by
  have hs : atomSpan ⟨1742,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1742,by decide⟩ = (⟨2013223,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1742,by decide⟩ = (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1742_0_0j0
  · exact n1742_0_0j1
  · exact n1742_0_0j2
  · exact n1742_0_0j3
  · exact n1742_0_0j4
  · exact n1742_0_0j5
  · exact n1742_0_0j6
  · exact n1742_0_0j7
  · exact n1742_0_0j8
  · exact n1742_0_0j9
  · exact n1742_0_0j10
private theorem n1743_0_0j0 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t0
private theorem n1743_0_0j1 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t1
private theorem n1743_0_0j2 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t2
private theorem n1743_0_0j3 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t3
private theorem n1743_0_0j5 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t5
private theorem n1743_0_0j6 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1743_0_0v (fun _ => activeSpan122) n1743_0_0t6
private theorem n1743_0_0j7 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t7
private theorem n1743_0_0j8 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t8
private theorem n1743_0_0j9 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1743_0_0v (by simp) n1743_0_0t9
private theorem n1743_0_0j4 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1743_valid endpointValue1744_valid endpointPass1743_4
private theorem n1743_0_0j10 : SpanFeatureComponent (atomOwner ⟨1743,by decide⟩) 122 (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1743_valid endpointValue1744_valid endpointPass1743_10
theorem atomReplay1743 : Numerics.SpanFeatureBounds (atomOwner ⟨1743,by decide⟩) (atomSpan ⟨1743,by decide⟩) (atomLeft ⟨1743,by decide⟩) (atomRight ⟨1743,by decide⟩) := by
  have hs : atomSpan ⟨1743,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1743,by decide⟩ = (⟨27831096503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1743,by decide⟩ = (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1743_0_0j0
  · exact n1743_0_0j1
  · exact n1743_0_0j2
  · exact n1743_0_0j3
  · exact n1743_0_0j4
  · exact n1743_0_0j5
  · exact n1743_0_0j6
  · exact n1743_0_0j7
  · exact n1743_0_0j8
  · exact n1743_0_0j9
  · exact n1743_0_0j10
private theorem n1744_0_0j0 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t0
private theorem n1744_0_0j1 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t1
private theorem n1744_0_0j2 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t2
private theorem n1744_0_0j3 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t3
private theorem n1744_0_0j5 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t5
private theorem n1744_0_0j6 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1744_0_0v (fun _ => activeSpan122) n1744_0_0t6
private theorem n1744_0_0j7 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t7
private theorem n1744_0_0j8 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t8
private theorem n1744_0_0j9 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1744_0_0v (by simp) n1744_0_0t9
private theorem n1744_0_0j4 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1744_valid endpointValue1745_valid endpointPass1744_4
private theorem n1744_0_0j10 : SpanFeatureComponent (atomOwner ⟨1744,by decide⟩) 122 (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1744_valid endpointValue1745_valid endpointPass1744_10
theorem atomReplay1744 : Numerics.SpanFeatureBounds (atomOwner ⟨1744,by decide⟩) (atomSpan ⟨1744,by decide⟩) (atomLeft ⟨1744,by decide⟩) (atomRight ⟨1744,by decide⟩) := by
  have hs : atomSpan ⟨1744,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1744,by decide⟩ = (⟨3478924619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1744,by decide⟩ = (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1744_0_0j0
  · exact n1744_0_0j1
  · exact n1744_0_0j2
  · exact n1744_0_0j3
  · exact n1744_0_0j4
  · exact n1744_0_0j5
  · exact n1744_0_0j6
  · exact n1744_0_0j7
  · exact n1744_0_0j8
  · exact n1744_0_0j9
  · exact n1744_0_0j10
private theorem n1745_0_0j0 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t0
private theorem n1745_0_0j1 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t1
private theorem n1745_0_0j2 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t2
private theorem n1745_0_0j3 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t3
private theorem n1745_0_0j5 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t5
private theorem n1745_0_0j6 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1745_0_0v (fun _ => activeSpan122) n1745_0_0t6
private theorem n1745_0_0j7 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t7
private theorem n1745_0_0j8 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t8
private theorem n1745_0_0j9 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1745_0_0v (by simp) n1745_0_0t9
private theorem n1745_0_0j4 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1745_valid endpointValue1746_valid endpointPass1745_4
private theorem n1745_0_0j10 : SpanFeatureComponent (atomOwner ⟨1745,by decide⟩) 122 (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) (⟨86974981,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1745_valid endpointValue1746_valid endpointPass1745_10
theorem atomReplay1745 : Numerics.SpanFeatureBounds (atomOwner ⟨1745,by decide⟩) (atomSpan ⟨1745,by decide⟩) (atomLeft ⟨1745,by decide⟩) (atomRight ⟨1745,by decide⟩) := by
  have hs : atomSpan ⟨1745,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1745,by decide⟩ = (⟨1030803559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1745,by decide⟩ = (⟨86974981,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1745_0_0j0
  · exact n1745_0_0j1
  · exact n1745_0_0j2
  · exact n1745_0_0j3
  · exact n1745_0_0j4
  · exact n1745_0_0j5
  · exact n1745_0_0j6
  · exact n1745_0_0j7
  · exact n1745_0_0j8
  · exact n1745_0_0j9
  · exact n1745_0_0j10
private theorem n1746_0_0j0 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t0
private theorem n1746_0_0j1 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t1
private theorem n1746_0_0j2 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t2
private theorem n1746_0_0j3 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t3
private theorem n1746_0_0j5 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t5
private theorem n1746_0_0j6 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1746_0_0v (fun _ => activeSpan122) n1746_0_0t6
private theorem n1746_0_0j7 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t7
private theorem n1746_0_0j8 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t8
private theorem n1746_0_0j9 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1746_0_0v (by simp) n1746_0_0t9
private theorem n1746_0_0j4 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1746_valid endpointValue1747_valid endpointPass1746_4
private theorem n1746_0_0j10 : SpanFeatureComponent (atomOwner ⟨1746,by decide⟩) 122 (⟨86974981,141557760,by decide,by decide⟩ : ℚ) (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1746_valid endpointValue1747_valid endpointPass1746_10
theorem atomReplay1746 : Numerics.SpanFeatureBounds (atomOwner ⟨1746,by decide⟩) (atomSpan ⟨1746,by decide⟩) (atomLeft ⟨1746,by decide⟩) (atomRight ⟨1746,by decide⟩) := by
  have hs : atomSpan ⟨1746,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1746,by decide⟩ = (⟨86974981,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1746,by decide⟩ = (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1746_0_0j0
  · exact n1746_0_0j1
  · exact n1746_0_0j2
  · exact n1746_0_0j3
  · exact n1746_0_0j4
  · exact n1746_0_0j5
  · exact n1746_0_0j6
  · exact n1746_0_0j7
  · exact n1746_0_0j8
  · exact n1746_0_0j9
  · exact n1746_0_0j10
private theorem n1747_0_0j0 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t0
private theorem n1747_0_0j1 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t1
private theorem n1747_0_0j2 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t2
private theorem n1747_0_0j3 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t3
private theorem n1747_0_0j5 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t5
private theorem n1747_0_0j6 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1747_0_0v (fun _ => activeSpan122) n1747_0_0t6
private theorem n1747_0_0j7 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t7
private theorem n1747_0_0j8 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t8
private theorem n1747_0_0j9 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1747_0_0v (by simp) n1747_0_0t9
private theorem n1747_0_0j4 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1747_valid endpointValue1748_valid endpointPass1747_4
private theorem n1747_0_0j10 : SpanFeatureComponent (atomOwner ⟨1747,by decide⟩) 122 (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) (⟨128854563,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1747_valid endpointValue1748_valid endpointPass1747_10
theorem atomReplay1747 : Numerics.SpanFeatureBounds (atomOwner ⟨1747,by decide⟩) (atomSpan ⟨1747,by decide⟩) (atomLeft ⟨1747,by decide⟩) (atomRight ⟨1747,by decide⟩) := by
  have hs : atomSpan ⟨1747,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1747,by decide⟩ = (⟨27832290427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1747,by decide⟩ = (⟨128854563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1747_0_0j0
  · exact n1747_0_0j1
  · exact n1747_0_0j2
  · exact n1747_0_0j3
  · exact n1747_0_0j4
  · exact n1747_0_0j5
  · exact n1747_0_0j6
  · exact n1747_0_0j7
  · exact n1747_0_0j8
  · exact n1747_0_0j9
  · exact n1747_0_0j10
private theorem n1748_0_0j0 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t0
private theorem n1748_0_0j1 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t1
private theorem n1748_0_0j2 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t2
private theorem n1748_0_0j3 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t3
private theorem n1748_0_0j5 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t5
private theorem n1748_0_0j6 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1748_0_0v (fun _ => activeSpan122) n1748_0_0t6
private theorem n1748_0_0j7 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t7
private theorem n1748_0_0j8 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t8
private theorem n1748_0_0j9 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1748_0_0v (by simp) n1748_0_0t9
private theorem n1748_0_0j4 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1748_valid endpointValue1749_valid endpointPass1748_4
private theorem n1748_0_0j10 : SpanFeatureComponent (atomOwner ⟨1748,by decide⟩) 122 (⟨128854563,209715200,by decide,by decide⟩ : ℚ) (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1748_valid endpointValue1749_valid endpointPass1748_10
theorem atomReplay1748 : Numerics.SpanFeatureBounds (atomOwner ⟨1748,by decide⟩) (atomSpan ⟨1748,by decide⟩) (atomLeft ⟨1748,by decide⟩) (atomRight ⟨1748,by decide⟩) := by
  have hs : atomSpan ⟨1748,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1748,by decide⟩ = (⟨128854563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1748,by decide⟩ = (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1748_0_0j0
  · exact n1748_0_0j1
  · exact n1748_0_0j2
  · exact n1748_0_0j3
  · exact n1748_0_0j4
  · exact n1748_0_0j5
  · exact n1748_0_0j6
  · exact n1748_0_0j7
  · exact n1748_0_0j8
  · exact n1748_0_0j9
  · exact n1748_0_0j10
private theorem n1749_0_0j0 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t0
private theorem n1749_0_0j1 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t1
private theorem n1749_0_0j2 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t2
private theorem n1749_0_0j3 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t3
private theorem n1749_0_0j5 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t5
private theorem n1749_0_0j6 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1749_0_0v (fun _ => activeSpan122) n1749_0_0t6
private theorem n1749_0_0j7 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t7
private theorem n1749_0_0j8 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t8
private theorem n1749_0_0j9 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1749_0_0v (by simp) n1749_0_0t9
private theorem n1749_0_0j4 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1749_valid endpointValue1750_valid endpointPass1749_4
private theorem n1749_0_0j10 : SpanFeatureComponent (atomOwner ⟨1749,by decide⟩) 122 (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) (⟨849401,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1749_valid endpointValue1750_valid endpointPass1749_10
theorem atomReplay1749 : Numerics.SpanFeatureBounds (atomOwner ⟨1749,by decide⟩) (atomSpan ⟨1749,by decide⟩) (atomLeft ⟨1749,by decide⟩) (atomRight ⟨1749,by decide⟩) := by
  have hs : atomSpan ⟨1749,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1749,by decide⟩ = (⟨27832879457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1749,by decide⟩ = (⟨849401,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1749_0_0j0
  · exact n1749_0_0j1
  · exact n1749_0_0j2
  · exact n1749_0_0j3
  · exact n1749_0_0j4
  · exact n1749_0_0j5
  · exact n1749_0_0j6
  · exact n1749_0_0j7
  · exact n1749_0_0j8
  · exact n1749_0_0j9
  · exact n1749_0_0j10
private theorem n1750_0_0j0 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t0
private theorem n1750_0_0j1 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t1
private theorem n1750_0_0j2 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t2
private theorem n1750_0_0j3 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t3
private theorem n1750_0_0j5 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t5
private theorem n1750_0_0j6 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1750_0_0v (fun _ => activeSpan122) n1750_0_0t6
private theorem n1750_0_0j7 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t7
private theorem n1750_0_0j8 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t8
private theorem n1750_0_0j9 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1750_0_0v (by simp) n1750_0_0t9
private theorem n1750_0_0j4 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1750_valid endpointValue1751_valid endpointPass1750_4
private theorem n1750_0_0j10 : SpanFeatureComponent (atomOwner ⟨1750,by decide⟩) 122 (⟨849401,1382400,by decide,by decide⟩ : ℚ) (⟨206173801,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1750_valid endpointValue1751_valid endpointPass1750_10
theorem atomReplay1750 : Numerics.SpanFeatureBounds (atomOwner ⟨1750,by decide⟩) (atomSpan ⟨1750,by decide⟩) (atomLeft ⟨1750,by decide⟩) (atomRight ⟨1750,by decide⟩) := by
  have hs : atomSpan ⟨1750,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1750,by decide⟩ = (⟨849401,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1750,by decide⟩ = (⟨206173801,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1750_0_0j0
  · exact n1750_0_0j1
  · exact n1750_0_0j2
  · exact n1750_0_0j3
  · exact n1750_0_0j4
  · exact n1750_0_0j5
  · exact n1750_0_0j6
  · exact n1750_0_0j7
  · exact n1750_0_0j8
  · exact n1750_0_0j9
  · exact n1750_0_0j10
private theorem n1751_0_0j0 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t0
private theorem n1751_0_0j1 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t1
private theorem n1751_0_0j2 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t2
private theorem n1751_0_0j3 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t3
private theorem n1751_0_0j5 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t5
private theorem n1751_0_0j6 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1751_0_0v (fun _ => activeSpan122) n1751_0_0t6
private theorem n1751_0_0j7 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t7
private theorem n1751_0_0j8 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t8
private theorem n1751_0_0j9 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1751_0_0v (by simp) n1751_0_0t9
private theorem n1751_0_0j4 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1751_valid endpointValue1752_valid endpointPass1751_4
private theorem n1751_0_0j10 : SpanFeatureComponent (atomOwner ⟨1751,by decide⟩) 122 (⟨206173801,335544320,by decide,by decide⟩ : ℚ) (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1751_valid endpointValue1752_valid endpointPass1751_10
theorem atomReplay1751 : Numerics.SpanFeatureBounds (atomOwner ⟨1751,by decide⟩) (atomSpan ⟨1751,by decide⟩) (atomLeft ⟨1751,by decide⟩) (atomRight ⟨1751,by decide⟩) := by
  have hs : atomSpan ⟨1751,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1751,by decide⟩ = (⟨206173801,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1751,by decide⟩ = (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1751_0_0j0
  · exact n1751_0_0j1
  · exact n1751_0_0j2
  · exact n1751_0_0j3
  · exact n1751_0_0j4
  · exact n1751_0_0j5
  · exact n1751_0_0j6
  · exact n1751_0_0j7
  · exact n1751_0_0j8
  · exact n1751_0_0j9
  · exact n1751_0_0j10
private theorem n1752_0_0j0 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t0
private theorem n1752_0_0j1 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t1
private theorem n1752_0_0j2 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t2
private theorem n1752_0_0j3 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t3
private theorem n1752_0_0j5 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t5
private theorem n1752_0_0j6 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1752_0_0v (fun _ => activeSpan122) n1752_0_0t6
private theorem n1752_0_0j7 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t7
private theorem n1752_0_0j8 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t8
private theorem n1752_0_0j9 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1752_0_0v (by simp) n1752_0_0t9
private theorem n1752_0_0j4 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1752_valid endpointValue1753_valid endpointPass1752_4
private theorem n1752_0_0j10 : SpanFeatureComponent (atomOwner ⟨1752,by decide⟩) 122 (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1752_valid endpointValue1753_valid endpointPass1752_10
theorem atomReplay1752 : Numerics.SpanFeatureBounds (atomOwner ⟨1752,by decide⟩) (atomSpan ⟨1752,by decide⟩) (atomLeft ⟨1752,by decide⟩) (atomRight ⟨1752,by decide⟩) := by
  have hs : atomSpan ⟨1752,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1752,by decide⟩ = (⟨3479219119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1752,by decide⟩ = (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1752_0_0j0
  · exact n1752_0_0j1
  · exact n1752_0_0j2
  · exact n1752_0_0j3
  · exact n1752_0_0j4
  · exact n1752_0_0j5
  · exact n1752_0_0j6
  · exact n1752_0_0j7
  · exact n1752_0_0j8
  · exact n1752_0_0j9
  · exact n1752_0_0j10
private theorem n1753_0_0j0 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t0
private theorem n1753_0_0j1 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t1
private theorem n1753_0_0j2 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t2
private theorem n1753_0_0j3 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t3
private theorem n1753_0_0j5 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t5
private theorem n1753_0_0j6 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1753_0_0v (fun _ => activeSpan122) n1753_0_0t6
private theorem n1753_0_0j7 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t7
private theorem n1753_0_0j8 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t8
private theorem n1753_0_0j9 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1753_0_0v (by simp) n1753_0_0t9
private theorem n1753_0_0j4 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1753_valid endpointValue1754_valid endpointPass1753_4
private theorem n1753_0_0j10 : SpanFeatureComponent (atomOwner ⟨1753,by decide⟩) 122 (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) (⟨16107829,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1753_valid endpointValue1754_valid endpointPass1753_10
theorem atomReplay1753 : Numerics.SpanFeatureBounds (atomOwner ⟨1753,by decide⟩) (atomSpan ⟨1753,by decide⟩) (atomLeft ⟨1753,by decide⟩) (atomRight ⟨1753,by decide⟩) := by
  have hs : atomSpan ⟨1753,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1753,by decide⟩ = (⟨27834041413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1753,by decide⟩ = (⟨16107829,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1753_0_0j0
  · exact n1753_0_0j1
  · exact n1753_0_0j2
  · exact n1753_0_0j3
  · exact n1753_0_0j4
  · exact n1753_0_0j5
  · exact n1753_0_0j6
  · exact n1753_0_0j7
  · exact n1753_0_0j8
  · exact n1753_0_0j9
  · exact n1753_0_0j10
private theorem n1754_0_0j0 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t0
private theorem n1754_0_0j1 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t1
private theorem n1754_0_0j2 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t2
private theorem n1754_0_0j3 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t3
private theorem n1754_0_0j5 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t5
private theorem n1754_0_0j6 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1754_0_0v (fun _ => activeSpan122) n1754_0_0t6
private theorem n1754_0_0j7 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t7
private theorem n1754_0_0j8 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t8
private theorem n1754_0_0j9 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1754_0_0v (by simp) n1754_0_0t9
private theorem n1754_0_0j4 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1754_valid endpointValue1755_valid endpointPass1754_4
private theorem n1754_0_0j10 : SpanFeatureComponent (atomOwner ⟨1754,by decide⟩) 122 (⟨16107829,26214400,by decide,by decide⟩ : ℚ) (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1754_valid endpointValue1755_valid endpointPass1754_10
theorem atomReplay1754 : Numerics.SpanFeatureBounds (atomOwner ⟨1754,by decide⟩) (atomSpan ⟨1754,by decide⟩) (atomLeft ⟨1754,by decide⟩) (atomRight ⟨1754,by decide⟩) := by
  have hs : atomSpan ⟨1754,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1754,by decide⟩ = (⟨16107829,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1754,by decide⟩ = (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1754_0_0j0
  · exact n1754_0_0j1
  · exact n1754_0_0j2
  · exact n1754_0_0j3
  · exact n1754_0_0j4
  · exact n1754_0_0j5
  · exact n1754_0_0j6
  · exact n1754_0_0j7
  · exact n1754_0_0j8
  · exact n1754_0_0j9
  · exact n1754_0_0j10
private theorem n1755_0_0j0 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t0
private theorem n1755_0_0j1 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t1
private theorem n1755_0_0j2 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t2
private theorem n1755_0_0j3 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t3
private theorem n1755_0_0j5 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t5
private theorem n1755_0_0j6 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1755_0_0v (fun _ => activeSpan122) n1755_0_0t6
private theorem n1755_0_0j7 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t7
private theorem n1755_0_0j8 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t8
private theorem n1755_0_0j9 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1755_0_0v (by simp) n1755_0_0t9
private theorem n1755_0_0j4 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1755_valid endpointValue1756_valid endpointPass1755_4
private theorem n1755_0_0j10 : SpanFeatureComponent (atomOwner ⟨1755,by decide⟩) 122 (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) (⟨139174493,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1755_valid endpointValue1756_valid endpointPass1755_10
theorem atomReplay1755 : Numerics.SpanFeatureBounds (atomOwner ⟨1755,by decide⟩) (atomSpan ⟨1755,by decide⟩) (atomLeft ⟨1755,by decide⟩) (atomRight ⟨1755,by decide⟩) := by
  have hs : atomSpan ⟨1755,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1755,by decide⟩ = (⟨27834614243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1755,by decide⟩ = (⟨139174493,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1755_0_0j0
  · exact n1755_0_0j1
  · exact n1755_0_0j2
  · exact n1755_0_0j3
  · exact n1755_0_0j4
  · exact n1755_0_0j5
  · exact n1755_0_0j6
  · exact n1755_0_0j7
  · exact n1755_0_0j8
  · exact n1755_0_0j9
  · exact n1755_0_0j10
private theorem n1756_0_0j0 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t0
private theorem n1756_0_0j1 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t1
private theorem n1756_0_0j2 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t2
private theorem n1756_0_0j3 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t3
private theorem n1756_0_0j5 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t5
private theorem n1756_0_0j6 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1756_0_0v (fun _ => activeSpan122) n1756_0_0t6
private theorem n1756_0_0j7 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t7
private theorem n1756_0_0j8 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t8
private theorem n1756_0_0j9 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1756_0_0v (by simp) n1756_0_0t9
private theorem n1756_0_0j4 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1756_valid endpointValue1757_valid endpointPass1756_4
private theorem n1756_0_0j10 : SpanFeatureComponent (atomOwner ⟨1756,by decide⟩) 122 (⟨139174493,226492416,by decide,by decide⟩ : ℚ) (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1756_valid endpointValue1757_valid endpointPass1756_10
theorem atomReplay1756 : Numerics.SpanFeatureBounds (atomOwner ⟨1756,by decide⟩) (atomSpan ⟨1756,by decide⟩) (atomLeft ⟨1756,by decide⟩) (atomRight ⟨1756,by decide⟩) := by
  have hs : atomSpan ⟨1756,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1756,by decide⟩ = (⟨139174493,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1756,by decide⟩ = (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1756_0_0j0
  · exact n1756_0_0j1
  · exact n1756_0_0j2
  · exact n1756_0_0j3
  · exact n1756_0_0j4
  · exact n1756_0_0j5
  · exact n1756_0_0j6
  · exact n1756_0_0j7
  · exact n1756_0_0j8
  · exact n1756_0_0j9
  · exact n1756_0_0j10
private theorem n1757_0_0j0 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t0
private theorem n1757_0_0j1 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t1
private theorem n1757_0_0j2 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t2
private theorem n1757_0_0j3 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t3
private theorem n1757_0_0j5 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t5
private theorem n1757_0_0j6 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1757_0_0v (fun _ => activeSpan122) n1757_0_0t6
private theorem n1757_0_0j7 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t7
private theorem n1757_0_0j8 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t8
private theorem n1757_0_0j9 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1757_0_0v (by simp) n1757_0_0t9
private theorem n1757_0_0j4 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1757_valid endpointValue1758_valid endpointPass1757_4
private theorem n1757_0_0j10 : SpanFeatureComponent (atomOwner ⟨1757,by decide⟩) 122 (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) (⟨54366139,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1757_valid endpointValue1758_valid endpointPass1757_10
theorem atomReplay1757 : Numerics.SpanFeatureBounds (atomOwner ⟨1757,by decide⟩) (atomSpan ⟨1757,by decide⟩) (atomLeft ⟨1757,by decide⟩) (atomRight ⟨1757,by decide⟩) := by
  have hs : atomSpan ⟨1757,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1757,by decide⟩ = (⟨1030932651,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1757,by decide⟩ = (⟨54366139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1757_0_0j0
  · exact n1757_0_0j1
  · exact n1757_0_0j2
  · exact n1757_0_0j3
  · exact n1757_0_0j4
  · exact n1757_0_0j5
  · exact n1757_0_0j6
  · exact n1757_0_0j7
  · exact n1757_0_0j8
  · exact n1757_0_0j9
  · exact n1757_0_0j10
private theorem n1758_0_0j0 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t0
private theorem n1758_0_0j1 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t1
private theorem n1758_0_0j2 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t2
private theorem n1758_0_0j3 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t3
private theorem n1758_0_0j5 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t5
private theorem n1758_0_0j6 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1758_0_0v (fun _ => activeSpan122) n1758_0_0t6
private theorem n1758_0_0j7 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t7
private theorem n1758_0_0j8 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t8
private theorem n1758_0_0j9 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1758_0_0v (by simp) n1758_0_0t9
private theorem n1758_0_0j4 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1758_valid endpointValue1759_valid endpointPass1758_4
private theorem n1758_0_0j10 : SpanFeatureComponent (atomOwner ⟨1758,by decide⟩) 122 (⟨54366139,88473600,by decide,by decide⟩ : ℚ) (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1758_valid endpointValue1759_valid endpointPass1758_10
theorem atomReplay1758 : Numerics.SpanFeatureBounds (atomOwner ⟨1758,by decide⟩) (atomSpan ⟨1758,by decide⟩) (atomLeft ⟨1758,by decide⟩) (atomRight ⟨1758,by decide⟩) := by
  have hs : atomSpan ⟨1758,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1758,by decide⟩ = (⟨54366139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1758,by decide⟩ = (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1758_0_0j0
  · exact n1758_0_0j1
  · exact n1758_0_0j2
  · exact n1758_0_0j3
  · exact n1758_0_0j4
  · exact n1758_0_0j5
  · exact n1758_0_0j6
  · exact n1758_0_0j7
  · exact n1758_0_0j8
  · exact n1758_0_0j9
  · exact n1758_0_0j10
private theorem n1759_0_0j0 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t0
private theorem n1759_0_0j1 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t1
private theorem n1759_0_0j2 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t2
private theorem n1759_0_0j3 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t3
private theorem n1759_0_0j5 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t5
private theorem n1759_0_0j6 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1759_0_0v (fun _ => activeSpan122) n1759_0_0t6
private theorem n1759_0_0j7 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t7
private theorem n1759_0_0j8 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t8
private theorem n1759_0_0j9 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1759_0_0v (by simp) n1759_0_0t9
private theorem n1759_0_0j4 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1759_valid endpointValue1760_valid endpointPass1759_4
private theorem n1759_0_0j10 : SpanFeatureComponent (atomOwner ⟨1759,by decide⟩) 122 (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) (⟨128870473,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1759_valid endpointValue1760_valid endpointPass1759_10
theorem atomReplay1759 : Numerics.SpanFeatureBounds (atomOwner ⟨1759,by decide⟩) (atomSpan ⟨1759,by decide⟩) (atomLeft ⟨1759,by decide⟩) (atomRight ⟨1759,by decide⟩) := by
  have hs : atomSpan ⟨1759,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1759,by decide⟩ = (⟨27835743367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1759,by decide⟩ = (⟨128870473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1759_0_0j0
  · exact n1759_0_0j1
  · exact n1759_0_0j2
  · exact n1759_0_0j3
  · exact n1759_0_0j4
  · exact n1759_0_0j5
  · exact n1759_0_0j6
  · exact n1759_0_0j7
  · exact n1759_0_0j8
  · exact n1759_0_0j9
  · exact n1759_0_0j10

theorem replayPart54 : CoversIndices AtomReplayed 1728 1760 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1728 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1728
  · intro h
    exact atomReplay1729
  · intro h
    exact atomReplay1730
  · intro h
    exact atomReplay1731
  · intro h
    exact atomReplay1732
  · intro h
    exact atomReplay1733
  · intro h
    exact atomReplay1734
  · intro h
    exact atomReplay1735
  · intro h
    exact atomReplay1736
  · intro h
    exact atomReplay1737
  · intro h
    exact atomReplay1738
  · intro h
    exact atomReplay1739
  · intro h
    exact atomReplay1740
  · intro h
    exact atomReplay1741
  · intro h
    exact atomReplay1742
  · intro h
    exact atomReplay1743
  · intro h
    exact atomReplay1744
  · intro h
    exact atomReplay1745
  · intro h
    exact atomReplay1746
  · intro h
    exact atomReplay1747
  · intro h
    exact atomReplay1748
  · intro h
    exact atomReplay1749
  · intro h
    exact atomReplay1750
  · intro h
    exact atomReplay1751
  · intro h
    exact atomReplay1752
  · intro h
    exact atomReplay1753
  · intro h
    exact atomReplay1754
  · intro h
    exact atomReplay1755
  · intro h
    exact atomReplay1756
  · intro h
    exact atomReplay1757
  · intro h
    exact atomReplay1758
  · intro h
    exact atomReplay1759
end Frankl.CertificateFeature
