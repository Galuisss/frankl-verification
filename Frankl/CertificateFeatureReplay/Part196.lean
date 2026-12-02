import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part196
import Frankl.CertificateFeatureReplay.Part194
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6272_0_0j0 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t0
private theorem n6272_0_0j1 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t1
private theorem n6272_0_0j2 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t2
private theorem n6272_0_0j3 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t3
private theorem n6272_0_0j5 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t5
private theorem n6272_0_0j6 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6272_0_0v (fun _ => activeSpan130) n6272_0_0t6
private theorem n6272_0_0j7 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t7
private theorem n6272_0_0j8 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t8
private theorem n6272_0_0j9 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6272_0_0v (by simp) n6272_0_0t9
private theorem n6272_0_0j4 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6272_valid endpointValue6273_valid endpointPass6272_4
private theorem n6272_0_0j10 : SpanFeatureComponent (atomOwner ⟨6272,by decide⟩) 130 (⟨17062191,26214400,by decide,by decide⟩ : ℚ) (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6272_valid endpointValue6273_valid endpointPass6272_10
theorem atomReplay6272 : Numerics.SpanFeatureBounds (atomOwner ⟨6272,by decide⟩) (atomSpan ⟨6272,by decide⟩) (atomLeft ⟨6272,by decide⟩) (atomRight ⟨6272,by decide⟩) := by
  have hs : atomSpan ⟨6272,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6272,by decide⟩ = (⟨17062191,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6272,by decide⟩ = (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6272_0_0j0
  · exact n6272_0_0j1
  · exact n6272_0_0j2
  · exact n6272_0_0j3
  · exact n6272_0_0j4
  · exact n6272_0_0j5
  · exact n6272_0_0j6
  · exact n6272_0_0j7
  · exact n6272_0_0j8
  · exact n6272_0_0j9
  · exact n6272_0_0j10
private theorem n6273_0_0j0 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t0
private theorem n6273_0_0j1 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t1
private theorem n6273_0_0j2 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t2
private theorem n6273_0_0j3 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t3
private theorem n6273_0_0j5 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t5
private theorem n6273_0_0j6 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6273_0_0v (fun _ => activeSpan130) n6273_0_0t6
private theorem n6273_0_0j7 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t7
private theorem n6273_0_0j8 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t8
private theorem n6273_0_0j9 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6273_0_0v (by simp) n6273_0_0t9
private theorem n6273_0_0j4 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6273_valid endpointValue6274_valid endpointPass6273_4
private theorem n6273_0_0j10 : SpanFeatureComponent (atomOwner ⟨6273,by decide⟩) 130 (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6273_valid endpointValue6274_valid endpointPass6273_10
theorem atomReplay6273 : Numerics.SpanFeatureBounds (atomOwner ⟨6273,by decide⟩) (atomSpan ⟨6273,by decide⟩) (atomLeft ⟨6273,by decide⟩) (atomRight ⟨6273,by decide⟩) := by
  have hs : atomSpan ⟨6273,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6273,by decide⟩ = (⟨5896762351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6273,by decide⟩ = (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6273_0_0j0
  · exact n6273_0_0j1
  · exact n6273_0_0j2
  · exact n6273_0_0j3
  · exact n6273_0_0j4
  · exact n6273_0_0j5
  · exact n6273_0_0j6
  · exact n6273_0_0j7
  · exact n6273_0_0j8
  · exact n6273_0_0j9
  · exact n6273_0_0j10
private theorem n6274_0_0j0 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t0
private theorem n6274_0_0j1 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t1
private theorem n6274_0_0j2 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t2
private theorem n6274_0_0j3 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t3
private theorem n6274_0_0j5 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t5
private theorem n6274_0_0j6 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6274_0_0v (fun _ => activeSpan130) n6274_0_0t6
private theorem n6274_0_0j7 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t7
private theorem n6274_0_0j8 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t8
private theorem n6274_0_0j9 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6274_0_0v (by simp) n6274_0_0t9
private theorem n6274_0_0j4 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6274_valid endpointValue6275_valid endpointPass6274_4
private theorem n6274_0_0j10 : SpanFeatureComponent (atomOwner ⟨6274,by decide⟩) 130 (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) (⟨218403751,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6274_valid endpointValue6275_valid endpointPass6274_10
theorem atomReplay6274 : Numerics.SpanFeatureBounds (atomOwner ⟨6274,by decide⟩) (atomSpan ⟨6274,by decide⟩) (atomLeft ⟨6274,by decide⟩) (atomRight ⟨6274,by decide⟩) := by
  have hs : atomSpan ⟨6274,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6274,by decide⟩ = (⟨3685519817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6274,by decide⟩ = (⟨218403751,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6274_0_0j0
  · exact n6274_0_0j1
  · exact n6274_0_0j2
  · exact n6274_0_0j3
  · exact n6274_0_0j4
  · exact n6274_0_0j5
  · exact n6274_0_0j6
  · exact n6274_0_0j7
  · exact n6274_0_0j8
  · exact n6274_0_0j9
  · exact n6274_0_0j10
private theorem n6275_0_0j0 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t0
private theorem n6275_0_0j1 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t1
private theorem n6275_0_0j2 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t2
private theorem n6275_0_0j3 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t3
private theorem n6275_0_0j5 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t5
private theorem n6275_0_0j6 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6275_0_0v (fun _ => activeSpan130) n6275_0_0t6
private theorem n6275_0_0j7 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t7
private theorem n6275_0_0j8 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t8
private theorem n6275_0_0j9 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6275_0_0v (by simp) n6275_0_0t9
private theorem n6275_0_0j4 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6275_valid endpointValue6276_valid endpointPass6275_4
private theorem n6275_0_0j10 : SpanFeatureComponent (atomOwner ⟨6275,by decide⟩) 130 (⟨218403751,335544320,by decide,by decide⟩ : ℚ) (⟨7198451,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6275_valid endpointValue6276_valid endpointPass6275_10
theorem atomReplay6275 : Numerics.SpanFeatureBounds (atomOwner ⟨6275,by decide⟩) (atomSpan ⟨6275,by decide⟩) (atomLeft ⟨6275,by decide⟩) (atomRight ⟨6275,by decide⟩) := by
  have hs : atomSpan ⟨6275,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6275,by decide⟩ = (⟨218403751,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6275,by decide⟩ = (⟨7198451,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6275_0_0j0
  · exact n6275_0_0j1
  · exact n6275_0_0j2
  · exact n6275_0_0j3
  · exact n6275_0_0j4
  · exact n6275_0_0j5
  · exact n6275_0_0j6
  · exact n6275_0_0j7
  · exact n6275_0_0j8
  · exact n6275_0_0j9
  · exact n6275_0_0j10
private theorem n6276_0_0j0 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t0
private theorem n6276_0_0j1 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t1
private theorem n6276_0_0j2 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t2
private theorem n6276_0_0j3 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t3
private theorem n6276_0_0j5 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t5
private theorem n6276_0_0j6 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6276_0_0v (fun _ => activeSpan130) n6276_0_0t6
private theorem n6276_0_0j7 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t7
private theorem n6276_0_0j8 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t8
private theorem n6276_0_0j9 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6276_0_0v (by simp) n6276_0_0t9
private theorem n6276_0_0j4 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6276_valid endpointValue6277_valid endpointPass6276_4
private theorem n6276_0_0j10 : SpanFeatureComponent (atomOwner ⟨6276,by decide⟩) 130 (⟨7198451,11059200,by decide,by decide⟩ : ℚ) (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6276_valid endpointValue6277_valid endpointPass6276_10
theorem atomReplay6276 : Numerics.SpanFeatureBounds (atomOwner ⟨6276,by decide⟩) (atomSpan ⟨6276,by decide⟩) (atomLeft ⟨6276,by decide⟩) (atomRight ⟨6276,by decide⟩) := by
  have hs : atomSpan ⟨6276,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6276,by decide⟩ = (⟨7198451,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6276,by decide⟩ = (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6276_0_0j0
  · exact n6276_0_0j1
  · exact n6276_0_0j2
  · exact n6276_0_0j3
  · exact n6276_0_0j4
  · exact n6276_0_0j5
  · exact n6276_0_0j6
  · exact n6276_0_0j7
  · exact n6276_0_0j8
  · exact n6276_0_0j9
  · exact n6276_0_0j10
private theorem n6277_0_0j0 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t0
private theorem n6277_0_0j1 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t1
private theorem n6277_0_0j2 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t2
private theorem n6277_0_0j3 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t3
private theorem n6277_0_0j5 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t5
private theorem n6277_0_0j6 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6277_0_0v (fun _ => activeSpan130) n6277_0_0t6
private theorem n6277_0_0j7 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t7
private theorem n6277_0_0j8 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t8
private theorem n6277_0_0j9 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6277_0_0v (by simp) n6277_0_0t9
private theorem n6277_0_0j4 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6277_valid endpointValue6278_valid endpointPass6277_4
private theorem n6277_0_0j10 : SpanFeatureComponent (atomOwner ⟨6277,by decide⟩) 130 (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) (⟨27301441,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6277_valid endpointValue6278_valid endpointPass6277_10
theorem atomReplay6277 : Numerics.SpanFeatureBounds (atomOwner ⟨6277,by decide⟩) (atomSpan ⟨6277,by decide⟩) (atomLeft ⟨6277,by decide⟩) (atomRight ⟨6277,by decide⟩) := by
  have hs : atomSpan ⟨6277,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6277,by decide⟩ = (⟨29485205263,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6277,by decide⟩ = (⟨27301441,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6277_0_0j0
  · exact n6277_0_0j1
  · exact n6277_0_0j2
  · exact n6277_0_0j3
  · exact n6277_0_0j4
  · exact n6277_0_0j5
  · exact n6277_0_0j6
  · exact n6277_0_0j7
  · exact n6277_0_0j8
  · exact n6277_0_0j9
  · exact n6277_0_0j10
private theorem n6278_0_0j0 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t0
private theorem n6278_0_0j1 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t1
private theorem n6278_0_0j2 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t2
private theorem n6278_0_0j3 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t3
private theorem n6278_0_0j5 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t5
private theorem n6278_0_0j6 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6278_0_0v (fun _ => activeSpan130) n6278_0_0t6
private theorem n6278_0_0j7 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t7
private theorem n6278_0_0j8 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t8
private theorem n6278_0_0j9 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6278_0_0v (by simp) n6278_0_0t9
private theorem n6278_0_0j4 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6278_valid endpointValue6279_valid endpointPass6278_4
private theorem n6278_0_0j10 : SpanFeatureComponent (atomOwner ⟨6278,by decide⟩) 130 (⟨27301441,41943040,by decide,by decide⟩ : ℚ) (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6278_valid endpointValue6279_valid endpointPass6278_10
theorem atomReplay6278 : Numerics.SpanFeatureBounds (atomOwner ⟨6278,by decide⟩) (atomSpan ⟨6278,by decide⟩) (atomLeft ⟨6278,by decide⟩) (atomRight ⟨6278,by decide⟩) := by
  have hs : atomSpan ⟨6278,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6278,by decide⟩ = (⟨27301441,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6278,by decide⟩ = (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6278_0_0j0
  · exact n6278_0_0j1
  · exact n6278_0_0j2
  · exact n6278_0_0j3
  · exact n6278_0_0j4
  · exact n6278_0_0j5
  · exact n6278_0_0j6
  · exact n6278_0_0j7
  · exact n6278_0_0j8
  · exact n6278_0_0j9
  · exact n6278_0_0j10
private theorem n6279_0_0j0 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t0
private theorem n6279_0_0j1 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t1
private theorem n6279_0_0j2 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t2
private theorem n6279_0_0j3 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t3
private theorem n6279_0_0j5 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t5
private theorem n6279_0_0j6 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6279_0_0v (fun _ => activeSpan130) n6279_0_0t6
private theorem n6279_0_0j7 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t7
private theorem n6279_0_0j8 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t8
private theorem n6279_0_0j9 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6279_0_0v (by simp) n6279_0_0t9
private theorem n6279_0_0j4 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6279_valid endpointValue6280_valid endpointPass6279_4
private theorem n6279_0_0j10 : SpanFeatureComponent (atomOwner ⟨6279,by decide⟩) 130 (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) (⟨92144567,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6279_valid endpointValue6280_valid endpointPass6279_10
theorem atomReplay6279 : Numerics.SpanFeatureBounds (atomOwner ⟨6279,by decide⟩) (atomSpan ⟨6279,by decide⟩) (atomLeft ⟨6279,by decide⟩) (atomRight ⟨6279,by decide⟩) := by
  have hs : atomSpan ⟨6279,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6279,by decide⟩ = (⟨29485908341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6279,by decide⟩ = (⟨92144567,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6279_0_0j0
  · exact n6279_0_0j1
  · exact n6279_0_0j2
  · exact n6279_0_0j3
  · exact n6279_0_0j4
  · exact n6279_0_0j5
  · exact n6279_0_0j6
  · exact n6279_0_0j7
  · exact n6279_0_0j8
  · exact n6279_0_0j9
  · exact n6279_0_0j10
private theorem n6280_0_0j0 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t0
private theorem n6280_0_0j1 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t1
private theorem n6280_0_0j2 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t2
private theorem n6280_0_0j3 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t3
private theorem n6280_0_0j5 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t5
private theorem n6280_0_0j6 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6280_0_0v (fun _ => activeSpan130) n6280_0_0t6
private theorem n6280_0_0j7 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t7
private theorem n6280_0_0j8 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t8
private theorem n6280_0_0j9 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6280_0_0v (by simp) n6280_0_0t9
private theorem n6280_0_0j4 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6280_valid endpointValue6281_valid endpointPass6280_4
private theorem n6280_0_0j10 : SpanFeatureComponent (atomOwner ⟨6280,by decide⟩) 130 (⟨92144567,141557760,by decide,by decide⟩ : ℚ) (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6280_valid endpointValue6281_valid endpointPass6280_10
theorem atomReplay6280 : Numerics.SpanFeatureBounds (atomOwner ⟨6280,by decide⟩) (atomSpan ⟨6280,by decide⟩) (atomLeft ⟨6280,by decide⟩) (atomRight ⟨6280,by decide⟩) := by
  have hs : atomSpan ⟨6280,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6280,by decide⟩ = (⟨92144567,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6280,by decide⟩ = (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6280_0_0j0
  · exact n6280_0_0j1
  · exact n6280_0_0j2
  · exact n6280_0_0j3
  · exact n6280_0_0j4
  · exact n6280_0_0j5
  · exact n6280_0_0j6
  · exact n6280_0_0j7
  · exact n6280_0_0j8
  · exact n6280_0_0j9
  · exact n6280_0_0j10
private theorem n6281_0_0j0 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t0
private theorem n6281_0_0j1 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t1
private theorem n6281_0_0j2 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t2
private theorem n6281_0_0j3 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t3
private theorem n6281_0_0j5 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t5
private theorem n6281_0_0j6 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6281_0_0v (fun _ => activeSpan130) n6281_0_0t6
private theorem n6281_0_0j7 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t7
private theorem n6281_0_0j8 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t8
private theorem n6281_0_0j9 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6281_0_0v (by simp) n6281_0_0t9
private theorem n6281_0_0j4 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6281_valid endpointValue6282_valid endpointPass6281_4
private theorem n6281_0_0j10 : SpanFeatureComponent (atomOwner ⟨6281,by decide⟩) 130 (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6281_valid endpointValue6282_valid endpointPass6281_10
theorem atomReplay6281 : Numerics.SpanFeatureBounds (atomOwner ⟨6281,by decide⟩) (atomSpan ⟨6281,by decide⟩) (atomLeft ⟨6281,by decide⟩) (atomRight ⟨6281,by decide⟩) := by
  have hs : atomSpan ⟨6281,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6281,by decide⟩ = (⟨1092096873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6281,by decide⟩ = (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6281_0_0j0
  · exact n6281_0_0j1
  · exact n6281_0_0j2
  · exact n6281_0_0j3
  · exact n6281_0_0j4
  · exact n6281_0_0j5
  · exact n6281_0_0j6
  · exact n6281_0_0j7
  · exact n6281_0_0j8
  · exact n6281_0_0j9
  · exact n6281_0_0j10
private theorem n6282_0_0j0 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t0
private theorem n6282_0_0j1 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t1
private theorem n6282_0_0j2 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t2
private theorem n6282_0_0j3 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t3
private theorem n6282_0_0j5 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t5
private theorem n6282_0_0j6 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6282_0_0v (fun _ => activeSpan130) n6282_0_0t6
private theorem n6282_0_0j7 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t7
private theorem n6282_0_0j8 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t8
private theorem n6282_0_0j9 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6282_0_0v (by simp) n6282_0_0t9
private theorem n6282_0_0j4 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6282_valid endpointValue6283_valid endpointPass6282_4
private theorem n6282_0_0j10 : SpanFeatureComponent (atomOwner ⟨6282,by decide⟩) 130 (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6282_valid endpointValue6283_valid endpointPass6282_10
theorem atomReplay6282 : Numerics.SpanFeatureBounds (atomOwner ⟨6282,by decide⟩) (atomSpan ⟨6282,by decide⟩) (atomLeft ⟨6282,by decide⟩) (atomRight ⟨6282,by decide⟩) := by
  have hs : atomSpan ⟨6282,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6282,by decide⟩ = (⟨3685871341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6282,by decide⟩ = (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6282_0_0j0
  · exact n6282_0_0j1
  · exact n6282_0_0j2
  · exact n6282_0_0j3
  · exact n6282_0_0j4
  · exact n6282_0_0j5
  · exact n6282_0_0j6
  · exact n6282_0_0j7
  · exact n6282_0_0j8
  · exact n6282_0_0j9
  · exact n6282_0_0j10
private theorem n6283_0_0j0 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t0
private theorem n6283_0_0j1 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t1
private theorem n6283_0_0j2 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t2
private theorem n6283_0_0j3 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t3
private theorem n6283_0_0j5 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t5
private theorem n6283_0_0j6 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6283_0_0v (fun _ => activeSpan130) n6283_0_0t6
private theorem n6283_0_0j7 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t7
private theorem n6283_0_0j8 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t8
private theorem n6283_0_0j9 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6283_0_0v (by simp) n6283_0_0t9
private theorem n6283_0_0j4 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6283_valid endpointValue6284_valid endpointPass6283_4
private theorem n6283_0_0j10 : SpanFeatureComponent (atomOwner ⟨6283,by decide⟩) 130 (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) (⟨2133079,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6283_valid endpointValue6284_valid endpointPass6283_10
theorem atomReplay6283 : Numerics.SpanFeatureBounds (atomOwner ⟨6283,by decide⟩) (atomSpan ⟨6283,by decide⟩) (atomLeft ⟨6283,by decide⟩) (atomRight ⟨6283,by decide⟩) := by
  have hs : atomSpan ⟨6283,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6283,by decide⟩ = (⟨5897465381,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6283,by decide⟩ = (⟨2133079,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6283_0_0j0
  · exact n6283_0_0j1
  · exact n6283_0_0j2
  · exact n6283_0_0j3
  · exact n6283_0_0j4
  · exact n6283_0_0j5
  · exact n6283_0_0j6
  · exact n6283_0_0j7
  · exact n6283_0_0j8
  · exact n6283_0_0j9
  · exact n6283_0_0j10
private theorem n6284_0_0j0 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t0
private theorem n6284_0_0j1 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t1
private theorem n6284_0_0j2 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t2
private theorem n6284_0_0j3 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t3
private theorem n6284_0_0j5 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t5
private theorem n6284_0_0j6 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6284_0_0v (fun _ => activeSpan130) n6284_0_0t6
private theorem n6284_0_0j7 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t7
private theorem n6284_0_0j8 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t8
private theorem n6284_0_0j9 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6284_0_0v (by simp) n6284_0_0t9
private theorem n6284_0_0j4 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6284_valid endpointValue6285_valid endpointPass6284_4
private theorem n6284_0_0j10 : SpanFeatureComponent (atomOwner ⟨6284,by decide⟩) 130 (⟨2133079,3276800,by decide,by decide⟩ : ℚ) (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6284_valid endpointValue6285_valid endpointPass6284_10
theorem atomReplay6284 : Numerics.SpanFeatureBounds (atomOwner ⟨6284,by decide⟩) (atomSpan ⟨6284,by decide⟩) (atomLeft ⟨6284,by decide⟩) (atomRight ⟨6284,by decide⟩) := by
  have hs : atomSpan ⟨6284,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6284,by decide⟩ = (⟨2133079,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6284,by decide⟩ = (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6284_0_0j0
  · exact n6284_0_0j1
  · exact n6284_0_0j2
  · exact n6284_0_0j3
  · exact n6284_0_0j4
  · exact n6284_0_0j5
  · exact n6284_0_0j6
  · exact n6284_0_0j7
  · exact n6284_0_0j8
  · exact n6284_0_0j9
  · exact n6284_0_0j10
private theorem n6285_0_0j0 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t0
private theorem n6285_0_0j1 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t1
private theorem n6285_0_0j2 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t2
private theorem n6285_0_0j3 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t3
private theorem n6285_0_0j5 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t5
private theorem n6285_0_0j6 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6285_0_0v (fun _ => activeSpan130) n6285_0_0t6
private theorem n6285_0_0j7 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t7
private theorem n6285_0_0j8 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t8
private theorem n6285_0_0j9 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6285_0_0v (by simp) n6285_0_0t9
private theorem n6285_0_0j4 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6285_valid endpointValue6286_valid endpointPass6285_4
private theorem n6285_0_0j10 : SpanFeatureComponent (atomOwner ⟨6285,by decide⟩) 130 (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6285_valid endpointValue6286_valid endpointPass6285_10
theorem atomReplay6285 : Numerics.SpanFeatureBounds (atomOwner ⟨6285,by decide⟩) (atomSpan ⟨6285,by decide⟩) (atomLeft ⟨6285,by decide⟩) (atomRight ⟨6285,by decide⟩) := by
  have hs : atomSpan ⟨6285,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6285,by decide⟩ = (⟨5897608459,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6285,by decide⟩ = (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6285_0_0j0
  · exact n6285_0_0j1
  · exact n6285_0_0j2
  · exact n6285_0_0j3
  · exact n6285_0_0j4
  · exact n6285_0_0j5
  · exact n6285_0_0j6
  · exact n6285_0_0j7
  · exact n6285_0_0j8
  · exact n6285_0_0j9
  · exact n6285_0_0j10
private theorem n6286_0_0j0 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t0
private theorem n6286_0_0j1 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t1
private theorem n6286_0_0j2 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t2
private theorem n6286_0_0j3 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t3
private theorem n6286_0_0j5 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t5
private theorem n6286_0_0j6 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6286_0_0v (fun _ => activeSpan130) n6286_0_0t6
private theorem n6286_0_0j7 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t7
private theorem n6286_0_0j8 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t8
private theorem n6286_0_0j9 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6286_0_0v (by simp) n6286_0_0t9
private theorem n6286_0_0j4 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6286_valid endpointValue6287_valid endpointPass6286_4
private theorem n6286_0_0j10 : SpanFeatureComponent (atomOwner ⟨6286,by decide⟩) 130 (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6286_valid endpointValue6287_valid endpointPass6286_10
theorem atomReplay6286 : Numerics.SpanFeatureBounds (atomOwner ⟨6286,by decide⟩) (atomSpan ⟨6286,by decide⟩) (atomLeft ⟨6286,by decide⟩) (atomRight ⟨6286,by decide⟩) := by
  have hs : atomSpan ⟨6286,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6286,by decide⟩ = (⟨3686050187,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6286,by decide⟩ = (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6286_0_0j0
  · exact n6286_0_0j1
  · exact n6286_0_0j2
  · exact n6286_0_0j3
  · exact n6286_0_0j4
  · exact n6286_0_0j5
  · exact n6286_0_0j6
  · exact n6286_0_0j7
  · exact n6286_0_0j8
  · exact n6286_0_0j9
  · exact n6286_0_0j10
private theorem n6287_0_0j0 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t0
private theorem n6287_0_0j1 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t1
private theorem n6287_0_0j2 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t2
private theorem n6287_0_0j3 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t3
private theorem n6287_0_0j5 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t5
private theorem n6287_0_0j6 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6287_0_0v (fun _ => activeSpan130) n6287_0_0t6
private theorem n6287_0_0j7 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t7
private theorem n6287_0_0j8 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t8
private theorem n6287_0_0j9 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6287_0_0v (by simp) n6287_0_0t9
private theorem n6287_0_0j4 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6287_valid endpointValue6288_valid endpointPass6287_4
private theorem n6287_0_0j10 : SpanFeatureComponent (atomOwner ⟨6287,by decide⟩) 130 (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) (⟨92153509,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6287_valid endpointValue6288_valid endpointPass6287_10
theorem atomReplay6287 : Numerics.SpanFeatureBounds (atomOwner ⟨6287,by decide⟩) (atomSpan ⟨6287,by decide⟩) (atomLeft ⟨6287,by decide⟩) (atomRight ⟨6287,by decide⟩) := by
  have hs : atomSpan ⟨6287,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6287,by decide⟩ = (⟨1092176359,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6287,by decide⟩ = (⟨92153509,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6287_0_0j0
  · exact n6287_0_0j1
  · exact n6287_0_0j2
  · exact n6287_0_0j3
  · exact n6287_0_0j4
  · exact n6287_0_0j5
  · exact n6287_0_0j6
  · exact n6287_0_0j7
  · exact n6287_0_0j8
  · exact n6287_0_0j9
  · exact n6287_0_0j10
private theorem n6288_0_0j0 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t0
private theorem n6288_0_0j1 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t1
private theorem n6288_0_0j2 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t2
private theorem n6288_0_0j3 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t3
private theorem n6288_0_0j5 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t5
private theorem n6288_0_0j6 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6288_0_0v (fun _ => activeSpan130) n6288_0_0t6
private theorem n6288_0_0j7 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t7
private theorem n6288_0_0j8 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t8
private theorem n6288_0_0j9 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6288_0_0v (by simp) n6288_0_0t9
private theorem n6288_0_0j4 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6288_valid endpointValue6289_valid endpointPass6288_4
private theorem n6288_0_0j10 : SpanFeatureComponent (atomOwner ⟨6288,by decide⟩) 130 (⟨92153509,141557760,by decide,by decide⟩ : ℚ) (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6288_valid endpointValue6289_valid endpointPass6288_10
theorem atomReplay6288 : Numerics.SpanFeatureBounds (atomOwner ⟨6288,by decide⟩) (atomSpan ⟨6288,by decide⟩) (atomLeft ⟨6288,by decide⟩) (atomRight ⟨6288,by decide⟩) := by
  have hs : atomSpan ⟨6288,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6288,by decide⟩ = (⟨92153509,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6288,by decide⟩ = (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6288_0_0j0
  · exact n6288_0_0j1
  · exact n6288_0_0j2
  · exact n6288_0_0j3
  · exact n6288_0_0j4
  · exact n6288_0_0j5
  · exact n6288_0_0j6
  · exact n6288_0_0j7
  · exact n6288_0_0j8
  · exact n6288_0_0j9
  · exact n6288_0_0j10
private theorem n6289_0_0j0 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t0
private theorem n6289_0_0j1 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t1
private theorem n6289_0_0j2 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t2
private theorem n6289_0_0j3 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t3
private theorem n6289_0_0j5 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t5
private theorem n6289_0_0j6 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6289_0_0v (fun _ => activeSpan130) n6289_0_0t6
private theorem n6289_0_0j7 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t7
private theorem n6289_0_0j8 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t8
private theorem n6289_0_0j9 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6289_0_0v (by simp) n6289_0_0t9
private theorem n6289_0_0j4 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6289_valid endpointValue6290_valid endpointPass6289_4
private theorem n6289_0_0j10 : SpanFeatureComponent (atomOwner ⟨6289,by decide⟩) 130 (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) (⟨5461083,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6289_valid endpointValue6290_valid endpointPass6289_10
theorem atomReplay6289 : Numerics.SpanFeatureBounds (atomOwner ⟨6289,by decide⟩) (atomSpan ⟨6289,by decide⟩) (atomLeft ⟨6289,by decide⟩) (atomRight ⟨6289,by decide⟩) := by
  have hs : atomSpan ⟨6289,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6289,by decide⟩ = (⟨29489485051,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6289,by decide⟩ = (⟨5461083,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6289_0_0j0
  · exact n6289_0_0j1
  · exact n6289_0_0j2
  · exact n6289_0_0j3
  · exact n6289_0_0j4
  · exact n6289_0_0j5
  · exact n6289_0_0j6
  · exact n6289_0_0j7
  · exact n6289_0_0j8
  · exact n6289_0_0j9
  · exact n6289_0_0j10
private theorem n6290_0_0j0 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t0
private theorem n6290_0_0j1 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t1
private theorem n6290_0_0j2 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t2
private theorem n6290_0_0j3 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t3
private theorem n6290_0_0j5 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t5
private theorem n6290_0_0j6 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6290_0_0v (fun _ => activeSpan130) n6290_0_0t6
private theorem n6290_0_0j7 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t7
private theorem n6290_0_0j8 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t8
private theorem n6290_0_0j9 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6290_0_0v (by simp) n6290_0_0t9
private theorem n6290_0_0j4 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6290_valid endpointValue6291_valid endpointPass6290_4
private theorem n6290_0_0j10 : SpanFeatureComponent (atomOwner ⟨6290,by decide⟩) 130 (⟨5461083,8388608,by decide,by decide⟩ : ℚ) (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6290_valid endpointValue6291_valid endpointPass6290_10
theorem atomReplay6290 : Numerics.SpanFeatureBounds (atomOwner ⟨6290,by decide⟩) (atomSpan ⟨6290,by decide⟩) (atomLeft ⟨6290,by decide⟩) (atomRight ⟨6290,by decide⟩) := by
  have hs : atomSpan ⟨6290,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6290,by decide⟩ = (⟨5461083,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6290,by decide⟩ = (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6290_0_0j0
  · exact n6290_0_0j1
  · exact n6290_0_0j2
  · exact n6290_0_0j3
  · exact n6290_0_0j4
  · exact n6290_0_0j5
  · exact n6290_0_0j6
  · exact n6290_0_0j7
  · exact n6290_0_0j8
  · exact n6290_0_0j9
  · exact n6290_0_0j10
private theorem n6291_0_0j0 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t0
private theorem n6291_0_0j1 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t1
private theorem n6291_0_0j2 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t2
private theorem n6291_0_0j3 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t3
private theorem n6291_0_0j5 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t5
private theorem n6291_0_0j6 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6291_0_0v (fun _ => activeSpan130) n6291_0_0t6
private theorem n6291_0_0j7 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t7
private theorem n6291_0_0j8 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t8
private theorem n6291_0_0j9 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6291_0_0v (by simp) n6291_0_0t9
private theorem n6291_0_0j4 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6291_valid endpointValue6292_valid endpointPass6291_4
private theorem n6291_0_0j10 : SpanFeatureComponent (atomOwner ⟨6291,by decide⟩) 130 (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) (⟨899981,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6291_valid endpointValue6292_valid endpointPass6291_10
theorem atomReplay6291 : Numerics.SpanFeatureBounds (atomOwner ⟨6291,by decide⟩) (atomSpan ⟨6291,by decide⟩) (atomLeft ⟨6291,by decide⟩) (atomRight ⟨6291,by decide⟩) := by
  have hs : atomSpan ⟨6291,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6291,by decide⟩ = (⟨29490212321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6291,by decide⟩ = (⟨899981,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6291_0_0j0
  · exact n6291_0_0j1
  · exact n6291_0_0j2
  · exact n6291_0_0j3
  · exact n6291_0_0j4
  · exact n6291_0_0j5
  · exact n6291_0_0j6
  · exact n6291_0_0j7
  · exact n6291_0_0j8
  · exact n6291_0_0j9
  · exact n6291_0_0j10
private theorem n6292_0_0j0 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t0
private theorem n6292_0_0j1 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t1
private theorem n6292_0_0j2 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t2
private theorem n6292_0_0j3 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t3
private theorem n6292_0_0j5 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t5
private theorem n6292_0_0j6 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6292_0_0v (fun _ => activeSpan130) n6292_0_0t6
private theorem n6292_0_0j7 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t7
private theorem n6292_0_0j8 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t8
private theorem n6292_0_0j9 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6292_0_0v (by simp) n6292_0_0t9
private theorem n6292_0_0j4 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6292_valid endpointValue6293_valid endpointPass6292_4
private theorem n6292_0_0j10 : SpanFeatureComponent (atomOwner ⟨6292,by decide⟩) 130 (⟨899981,1382400,by decide,by decide⟩ : ℚ) (⟨218451433,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6292_valid endpointValue6293_valid endpointPass6292_10
theorem atomReplay6292 : Numerics.SpanFeatureBounds (atomOwner ⟨6292,by decide⟩) (atomSpan ⟨6292,by decide⟩) (atomLeft ⟨6292,by decide⟩) (atomRight ⟨6292,by decide⟩) := by
  have hs : atomSpan ⟨6292,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6292,by decide⟩ = (⟨899981,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6292,by decide⟩ = (⟨218451433,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6292_0_0j0
  · exact n6292_0_0j1
  · exact n6292_0_0j2
  · exact n6292_0_0j3
  · exact n6292_0_0j4
  · exact n6292_0_0j5
  · exact n6292_0_0j6
  · exact n6292_0_0j7
  · exact n6292_0_0j8
  · exact n6292_0_0j9
  · exact n6292_0_0j10
private theorem n6293_0_0j0 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t0
private theorem n6293_0_0j1 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t1
private theorem n6293_0_0j2 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t2
private theorem n6293_0_0j3 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t3
private theorem n6293_0_0j5 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t5
private theorem n6293_0_0j6 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6293_0_0v (fun _ => activeSpan130) n6293_0_0t6
private theorem n6293_0_0j7 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t7
private theorem n6293_0_0j8 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t8
private theorem n6293_0_0j9 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6293_0_0v (by simp) n6293_0_0t9
private theorem n6293_0_0j4 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6293_valid endpointValue6294_valid endpointPass6293_4
private theorem n6293_0_0j10 : SpanFeatureComponent (atomOwner ⟨6293,by decide⟩) 130 (⟨218451433,335544320,by decide,by decide⟩ : ℚ) (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6293_valid endpointValue6294_valid endpointPass6293_10
theorem atomReplay6293 : Numerics.SpanFeatureBounds (atomOwner ⟨6293,by decide⟩) (atomSpan ⟨6293,by decide⟩) (atomLeft ⟨6293,by decide⟩) (atomRight ⟨6293,by decide⟩) := by
  have hs : atomSpan ⟨6293,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6293,by decide⟩ = (⟨218451433,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6293,by decide⟩ = (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6293_0_0j0
  · exact n6293_0_0j1
  · exact n6293_0_0j2
  · exact n6293_0_0j3
  · exact n6293_0_0j4
  · exact n6293_0_0j5
  · exact n6293_0_0j6
  · exact n6293_0_0j7
  · exact n6293_0_0j8
  · exact n6293_0_0j9
  · exact n6293_0_0j10
private theorem n6294_0_0j0 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t0
private theorem n6294_0_0j1 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t1
private theorem n6294_0_0j2 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t2
private theorem n6294_0_0j3 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t3
private theorem n6294_0_0j5 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t5
private theorem n6294_0_0j6 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6294_0_0v (fun _ => activeSpan130) n6294_0_0t6
private theorem n6294_0_0j7 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t7
private theorem n6294_0_0j8 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t8
private theorem n6294_0_0j9 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6294_0_0v (by simp) n6294_0_0t9
private theorem n6294_0_0j4 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6294_valid endpointValue6295_valid endpointPass6294_4
private theorem n6294_0_0j10 : SpanFeatureComponent (atomOwner ⟨6294,by decide⟩) 130 (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6294_valid endpointValue6295_valid endpointPass6294_10
theorem atomReplay6294 : Numerics.SpanFeatureBounds (atomOwner ⟨6294,by decide⟩) (atomSpan ⟨6294,by decide⟩) (atomLeft ⟨6294,by decide⟩) (atomRight ⟨6294,by decide⟩) := by
  have hs : atomSpan ⟨6294,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6294,by decide⟩ = (⟨3686413807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6294,by decide⟩ = (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6294_0_0j0
  · exact n6294_0_0j1
  · exact n6294_0_0j2
  · exact n6294_0_0j3
  · exact n6294_0_0j4
  · exact n6294_0_0j5
  · exact n6294_0_0j6
  · exact n6294_0_0j7
  · exact n6294_0_0j8
  · exact n6294_0_0j9
  · exact n6294_0_0j10
private theorem n6295_0_0j0 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t0
private theorem n6295_0_0j1 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t1
private theorem n6295_0_0j2 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t2
private theorem n6295_0_0j3 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t3
private theorem n6295_0_0j5 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t5
private theorem n6295_0_0j6 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6295_0_0v (fun _ => activeSpan130) n6295_0_0t6
private theorem n6295_0_0j7 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t7
private theorem n6295_0_0j8 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t8
private theorem n6295_0_0j9 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6295_0_0v (by simp) n6295_0_0t9
private theorem n6295_0_0j4 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6295_valid endpointValue6296_valid endpointPass6295_4
private theorem n6295_0_0j10 : SpanFeatureComponent (atomOwner ⟨6295,by decide⟩) 130 (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) (⟨17067157,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6295_valid endpointValue6296_valid endpointPass6295_10
theorem atomReplay6295 : Numerics.SpanFeatureBounds (atomOwner ⟨6295,by decide⟩) (atomSpan ⟨6295,by decide⟩) (atomLeft ⟨6295,by decide⟩) (atomRight ⟨6295,by decide⟩) := by
  have hs : atomSpan ⟨6295,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6295,by decide⟩ = (⟨5898335681,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6295,by decide⟩ = (⟨17067157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6295_0_0j0
  · exact n6295_0_0j1
  · exact n6295_0_0j2
  · exact n6295_0_0j3
  · exact n6295_0_0j4
  · exact n6295_0_0j5
  · exact n6295_0_0j6
  · exact n6295_0_0j7
  · exact n6295_0_0j8
  · exact n6295_0_0j9
  · exact n6295_0_0j10
private theorem n6296_0_0j0 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t0
private theorem n6296_0_0j1 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t1
private theorem n6296_0_0j2 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t2
private theorem n6296_0_0j3 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t3
private theorem n6296_0_0j5 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t5
private theorem n6296_0_0j6 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6296_0_0v (fun _ => activeSpan130) n6296_0_0t6
private theorem n6296_0_0j7 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t7
private theorem n6296_0_0j8 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t8
private theorem n6296_0_0j9 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6296_0_0v (by simp) n6296_0_0t9
private theorem n6296_0_0j4 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6296_valid endpointValue6297_valid endpointPass6296_4
private theorem n6296_0_0j10 : SpanFeatureComponent (atomOwner ⟨6296,by decide⟩) 130 (⟨17067157,26214400,by decide,by decide⟩ : ℚ) (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6296_valid endpointValue6297_valid endpointPass6296_10
theorem atomReplay6296 : Numerics.SpanFeatureBounds (atomOwner ⟨6296,by decide⟩) (atomSpan ⟨6296,by decide⟩) (atomLeft ⟨6296,by decide⟩) (atomRight ⟨6296,by decide⟩) := by
  have hs : atomSpan ⟨6296,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6296,by decide⟩ = (⟨17067157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6296,by decide⟩ = (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6296_0_0j0
  · exact n6296_0_0j1
  · exact n6296_0_0j2
  · exact n6296_0_0j3
  · exact n6296_0_0j4
  · exact n6296_0_0j5
  · exact n6296_0_0j6
  · exact n6296_0_0j7
  · exact n6296_0_0j8
  · exact n6296_0_0j9
  · exact n6296_0_0j10
private theorem n6297_0_0j0 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t0
private theorem n6297_0_0j1 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t1
private theorem n6297_0_0j2 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t2
private theorem n6297_0_0j3 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t3
private theorem n6297_0_0j5 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t5
private theorem n6297_0_0j6 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6297_0_0v (fun _ => activeSpan130) n6297_0_0t6
private theorem n6297_0_0j7 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t7
private theorem n6297_0_0j8 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t8
private theorem n6297_0_0j9 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6297_0_0v (by simp) n6297_0_0t9
private theorem n6297_0_0j4 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6297_valid endpointValue6298_valid endpointPass6297_4
private theorem n6297_0_0j10 : SpanFeatureComponent (atomOwner ⟨6297,by decide⟩) 130 (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6297_valid endpointValue6298_valid endpointPass6297_10
theorem atomReplay6297 : Numerics.SpanFeatureBounds (atomOwner ⟨6297,by decide⟩) (atomSpan ⟨6297,by decide⟩) (atomLeft ⟨6297,by decide⟩) (atomRight ⟨6297,by decide⟩) := by
  have hs : atomSpan ⟨6297,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6297,by decide⟩ = (⟨29492417123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6297,by decide⟩ = (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6297_0_0j0
  · exact n6297_0_0j1
  · exact n6297_0_0j2
  · exact n6297_0_0j3
  · exact n6297_0_0j4
  · exact n6297_0_0j5
  · exact n6297_0_0j6
  · exact n6297_0_0j7
  · exact n6297_0_0j8
  · exact n6297_0_0j9
  · exact n6297_0_0j10
private theorem n6298_0_0j0 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t0
private theorem n6298_0_0j1 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t1
private theorem n6298_0_0j2 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t2
private theorem n6298_0_0j3 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t3
private theorem n6298_0_0j5 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t5
private theorem n6298_0_0j6 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6298_0_0v (fun _ => activeSpan130) n6298_0_0t6
private theorem n6298_0_0j7 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t7
private theorem n6298_0_0j8 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t8
private theorem n6298_0_0j9 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6298_0_0v (by simp) n6298_0_0t9
private theorem n6298_0_0j4 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6298_valid endpointValue6299_valid endpointPass6298_4
private theorem n6298_0_0j10 : SpanFeatureComponent (atomOwner ⟨6298,by decide⟩) 130 (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6298_valid endpointValue6299_valid endpointPass6298_10
theorem atomReplay6298 : Numerics.SpanFeatureBounds (atomOwner ⟨6298,by decide⟩) (atomSpan ⟨6298,by decide⟩) (atomLeft ⟨6298,by decide⟩) (atomRight ⟨6298,by decide⟩) := by
  have hs : atomSpan ⟨6298,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6298,by decide⟩ = (⟨737319697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6298,by decide⟩ = (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6298_0_0j0
  · exact n6298_0_0j1
  · exact n6298_0_0j2
  · exact n6298_0_0j3
  · exact n6298_0_0j4
  · exact n6298_0_0j5
  · exact n6298_0_0j6
  · exact n6298_0_0j7
  · exact n6298_0_0j8
  · exact n6298_0_0j9
  · exact n6298_0_0j10
private theorem n6299_0_0j0 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t0
private theorem n6299_0_0j1 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t1
private theorem n6299_0_0j2 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t2
private theorem n6299_0_0j3 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t3
private theorem n6299_0_0j5 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t5
private theorem n6299_0_0j6 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6299_0_0v (fun _ => activeSpan130) n6299_0_0t6
private theorem n6299_0_0j7 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t7
private theorem n6299_0_0j8 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t8
private theorem n6299_0_0j9 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6299_0_0v (by simp) n6299_0_0t9
private theorem n6299_0_0j4 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6299_valid endpointValue6300_valid endpointPass6299_4
private theorem n6299_0_0j10 : SpanFeatureComponent (atomOwner ⟨6299,by decide⟩) 130 (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) (⟨11520911,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6299_valid endpointValue6300_valid endpointPass6299_10
theorem atomReplay6299 : Numerics.SpanFeatureBounds (atomOwner ⟨6299,by decide⟩) (atomSpan ⟨6299,by decide⟩) (atomLeft ⟨6299,by decide⟩) (atomRight ⟨6299,by decide⟩) := by
  have hs : atomSpan ⟨6299,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6299,by decide⟩ = (⟨1092339243,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6299,by decide⟩ = (⟨11520911,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6299_0_0j0
  · exact n6299_0_0j1
  · exact n6299_0_0j2
  · exact n6299_0_0j3
  · exact n6299_0_0j4
  · exact n6299_0_0j5
  · exact n6299_0_0j6
  · exact n6299_0_0j7
  · exact n6299_0_0j8
  · exact n6299_0_0j9
  · exact n6299_0_0j10
private theorem n6300_0_0j0 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t0
private theorem n6300_0_0j1 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t1
private theorem n6300_0_0j2 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t2
private theorem n6300_0_0j3 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t3
private theorem n6300_0_0j5 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t5
private theorem n6300_0_0j6 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6300_0_0v (fun _ => activeSpan130) n6300_0_0t6
private theorem n6300_0_0j7 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t7
private theorem n6300_0_0j8 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t8
private theorem n6300_0_0j9 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6300_0_0v (by simp) n6300_0_0t9
private theorem n6300_0_0j4 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6300_valid endpointValue6301_valid endpointPass6300_4
private theorem n6300_0_0j10 : SpanFeatureComponent (atomOwner ⟨6300,by decide⟩) 130 (⟨11520911,17694720,by decide,by decide⟩ : ℚ) (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6300_valid endpointValue6301_valid endpointPass6300_10
theorem atomReplay6300 : Numerics.SpanFeatureBounds (atomOwner ⟨6300,by decide⟩) (atomSpan ⟨6300,by decide⟩) (atomLeft ⟨6300,by decide⟩) (atomRight ⟨6300,by decide⟩) := by
  have hs : atomSpan ⟨6300,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6300,by decide⟩ = (⟨11520911,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6300,by decide⟩ = (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6300_0_0j0
  · exact n6300_0_0j1
  · exact n6300_0_0j2
  · exact n6300_0_0j3
  · exact n6300_0_0j4
  · exact n6300_0_0j5
  · exact n6300_0_0j6
  · exact n6300_0_0j7
  · exact n6300_0_0j8
  · exact n6300_0_0j9
  · exact n6300_0_0j10
private theorem n6301_0_0j0 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t0
private theorem n6301_0_0j1 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t1
private theorem n6301_0_0j2 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t2
private theorem n6301_0_0j3 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t3
private theorem n6301_0_0j5 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t5
private theorem n6301_0_0j6 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6301_0_0v (fun _ => activeSpan130) n6301_0_0t6
private theorem n6301_0_0j7 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t7
private theorem n6301_0_0j8 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t8
private theorem n6301_0_0j9 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6301_0_0v (by simp) n6301_0_0t9
private theorem n6301_0_0j4 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6301_valid endpointValue6302_valid endpointPass6301_4
private theorem n6301_0_0j10 : SpanFeatureComponent (atomOwner ⟨6301,by decide⟩) 130 (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) (⟨136547593,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6301_valid endpointValue6302_valid endpointPass6301_10
theorem atomReplay6301 : Numerics.SpanFeatureBounds (atomOwner ⟨6301,by decide⟩) (atomSpan ⟨6301,by decide⟩) (atomLeft ⟨6301,by decide⟩) (atomRight ⟨6301,by decide⟩) := by
  have hs : atomSpan ⟨6301,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6301,by decide⟩ = (⟨29493905671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6301,by decide⟩ = (⟨136547593,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6301_0_0j0
  · exact n6301_0_0j1
  · exact n6301_0_0j2
  · exact n6301_0_0j3
  · exact n6301_0_0j4
  · exact n6301_0_0j5
  · exact n6301_0_0j6
  · exact n6301_0_0j7
  · exact n6301_0_0j8
  · exact n6301_0_0j9
  · exact n6301_0_0j10
private theorem n6302_0_0j0 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t0
private theorem n6302_0_0j1 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t1
private theorem n6302_0_0j2 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t2
private theorem n6302_0_0j3 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t3
private theorem n6302_0_0j5 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t5
private theorem n6302_0_0j6 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6302_0_0v (fun _ => activeSpan130) n6302_0_0t6
private theorem n6302_0_0j7 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t7
private theorem n6302_0_0j8 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t8
private theorem n6302_0_0j9 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6302_0_0v (by simp) n6302_0_0t9
private theorem n6302_0_0j4 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6302_valid endpointValue6303_valid endpointPass6302_4
private theorem n6302_0_0j10 : SpanFeatureComponent (atomOwner ⟨6302,by decide⟩) 130 (⟨136547593,209715200,by decide,by decide⟩ : ℚ) (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6302_valid endpointValue6303_valid endpointPass6302_10
theorem atomReplay6302 : Numerics.SpanFeatureBounds (atomOwner ⟨6302,by decide⟩) (atomSpan ⟨6302,by decide⟩) (atomLeft ⟨6302,by decide⟩) (atomRight ⟨6302,by decide⟩) := by
  have hs : atomSpan ⟨6302,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6302,by decide⟩ = (⟨136547593,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6302,by decide⟩ = (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6302_0_0j0
  · exact n6302_0_0j1
  · exact n6302_0_0j2
  · exact n6302_0_0j3
  · exact n6302_0_0j4
  · exact n6302_0_0j5
  · exact n6302_0_0j6
  · exact n6302_0_0j7
  · exact n6302_0_0j8
  · exact n6302_0_0j9
  · exact n6302_0_0j10
private theorem n6303_0_0j0 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t0
private theorem n6303_0_0j1 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t1
private theorem n6303_0_0j2 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t2
private theorem n6303_0_0j3 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t3
private theorem n6303_0_0j5 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t5
private theorem n6303_0_0j6 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6303_0_0v (fun _ => activeSpan130) n6303_0_0t6
private theorem n6303_0_0j7 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t7
private theorem n6303_0_0j8 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t8
private theorem n6303_0_0j9 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6303_0_0v (by simp) n6303_0_0t9
private theorem n6303_0_0j4 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6303_valid endpointValue6304_valid endpointPass6303_4
private theorem n6303_0_0j10 : SpanFeatureComponent (atomOwner ⟨6303,by decide⟩) 130 (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) (⟨460859869,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6303_valid endpointValue6304_valid endpointPass6303_10
theorem atomReplay6303 : Numerics.SpanFeatureBounds (atomOwner ⟨6303,by decide⟩) (atomSpan ⟨6303,by decide⟩) (atomLeft ⟨6303,by decide⟩) (atomRight ⟨6303,by decide⟩) := by
  have hs : atomSpan ⟨6303,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6303,by decide⟩ = (⟨5898931081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6303,by decide⟩ = (⟨460859869,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6303_0_0j0
  · exact n6303_0_0j1
  · exact n6303_0_0j2
  · exact n6303_0_0j3
  · exact n6303_0_0j4
  · exact n6303_0_0j5
  · exact n6303_0_0j6
  · exact n6303_0_0j7
  · exact n6303_0_0j8
  · exact n6303_0_0j9
  · exact n6303_0_0j10

theorem replayPart196 : CoversIndices AtomReplayed 6272 6304 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6272 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6272
  · intro h
    exact atomReplay6273
  · intro h
    exact atomReplay6274
  · intro h
    exact atomReplay6275
  · intro h
    exact atomReplay6276
  · intro h
    exact atomReplay6277
  · intro h
    exact atomReplay6278
  · intro h
    exact atomReplay6279
  · intro h
    exact atomReplay6280
  · intro h
    exact atomReplay6281
  · intro h
    exact atomReplay6282
  · intro h
    exact atomReplay6283
  · intro h
    exact atomReplay6284
  · intro h
    exact atomReplay6285
  · intro h
    exact atomReplay6286
  · intro h
    exact atomReplay6287
  · intro h
    exact atomReplay6288
  · intro h
    exact atomReplay6289
  · intro h
    exact atomReplay6290
  · intro h
    exact atomReplay6291
  · intro h
    exact atomReplay6292
  · intro h
    exact atomReplay6293
  · intro h
    exact atomReplay6294
  · intro h
    exact atomReplay6295
  · intro h
    exact atomReplay6296
  · intro h
    exact atomReplay6297
  · intro h
    exact atomReplay6298
  · intro h
    exact atomReplay6299
  · intro h
    exact atomReplay6300
  · intro h
    exact atomReplay6301
  · intro h
    exact atomReplay6302
  · intro h
    exact atomReplay6303
end Frankl.CertificateFeature
