import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part081
import Frankl.CertificateFeatureReplay.Part079
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2592_0_0j0 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t0
private theorem n2592_0_0j1 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t1
private theorem n2592_0_0j2 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t2
private theorem n2592_0_0j3 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t3
private theorem n2592_0_0j5 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t5
private theorem n2592_0_0j6 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2592_0_0v (fun _ => activeSpan124) n2592_0_0t6
private theorem n2592_0_0j7 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t7
private theorem n2592_0_0j8 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t8
private theorem n2592_0_0j9 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2592_0_0v (by simp) n2592_0_0t9
private theorem n2592_0_0j4 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2592_valid endpointValue2593_valid endpointPass2592_4
private theorem n2592_0_0j10 : SpanFeatureComponent (atomOwner ⟨2592,by decide⟩) 124 (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2592_valid endpointValue2593_valid endpointPass2592_10
theorem atomReplay2592 : Numerics.SpanFeatureBounds (atomOwner ⟨2592,by decide⟩) (atomSpan ⟨2592,by decide⟩) (atomLeft ⟨2592,by decide⟩) (atomRight ⟨2592,by decide⟩) := by
  have hs : atomSpan ⟨2592,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2592,by decide⟩ = (⟨3520746973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2592,by decide⟩ = (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2592_0_0j0
  · exact n2592_0_0j1
  · exact n2592_0_0j2
  · exact n2592_0_0j3
  · exact n2592_0_0j4
  · exact n2592_0_0j5
  · exact n2592_0_0j6
  · exact n2592_0_0j7
  · exact n2592_0_0j8
  · exact n2592_0_0j9
  · exact n2592_0_0j10
private theorem n2593_0_0j0 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t0
private theorem n2593_0_0j1 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t1
private theorem n2593_0_0j2 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t2
private theorem n2593_0_0j3 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t3
private theorem n2593_0_0j5 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t5
private theorem n2593_0_0j6 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2593_0_0v (fun _ => activeSpan124) n2593_0_0t6
private theorem n2593_0_0j7 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t7
private theorem n2593_0_0j8 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t8
private theorem n2593_0_0j9 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2593_0_0v (by simp) n2593_0_0t9
private theorem n2593_0_0j4 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2593_valid endpointValue2594_valid endpointPass2593_4
private theorem n2593_0_0j10 : SpanFeatureComponent (atomOwner ⟨2593,by decide⟩) 124 (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) (⟨2037531,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2593_valid endpointValue2594_valid endpointPass2593_10
theorem atomReplay2593 : Numerics.SpanFeatureBounds (atomOwner ⟨2593,by decide⟩) (atomSpan ⟨2593,by decide⟩) (atomLeft ⟨2593,by decide⟩) (atomRight ⟨2593,by decide⟩) := by
  have hs : atomSpan ⟨2593,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2593,by decide⟩ = (⟨5633280389,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2593,by decide⟩ = (⟨2037531,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2593_0_0j0
  · exact n2593_0_0j1
  · exact n2593_0_0j2
  · exact n2593_0_0j3
  · exact n2593_0_0j4
  · exact n2593_0_0j5
  · exact n2593_0_0j6
  · exact n2593_0_0j7
  · exact n2593_0_0j8
  · exact n2593_0_0j9
  · exact n2593_0_0j10
private theorem n2594_0_0j0 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t0
private theorem n2594_0_0j1 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t1
private theorem n2594_0_0j2 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t2
private theorem n2594_0_0j3 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t3
private theorem n2594_0_0j5 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t5
private theorem n2594_0_0j6 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2594_0_0v (fun _ => activeSpan124) n2594_0_0t6
private theorem n2594_0_0j7 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t7
private theorem n2594_0_0j8 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t8
private theorem n2594_0_0j9 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2594_0_0v (by simp) n2594_0_0t9
private theorem n2594_0_0j4 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2594_valid endpointValue2595_valid endpointPass2594_4
private theorem n2594_0_0j10 : SpanFeatureComponent (atomOwner ⟨2594,by decide⟩) 124 (⟨2037531,3276800,by decide,by decide⟩ : ℚ) (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2594_valid endpointValue2595_valid endpointPass2594_10
theorem atomReplay2594 : Numerics.SpanFeatureBounds (atomOwner ⟨2594,by decide⟩) (atomSpan ⟨2594,by decide⟩) (atomLeft ⟨2594,by decide⟩) (atomRight ⟨2594,by decide⟩) := by
  have hs : atomSpan ⟨2594,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2594,by decide⟩ = (⟨2037531,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2594,by decide⟩ = (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2594_0_0j0
  · exact n2594_0_0j1
  · exact n2594_0_0j2
  · exact n2594_0_0j3
  · exact n2594_0_0j4
  · exact n2594_0_0j5
  · exact n2594_0_0j6
  · exact n2594_0_0j7
  · exact n2594_0_0j8
  · exact n2594_0_0j9
  · exact n2594_0_0j10
private theorem n2595_0_0j0 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t0
private theorem n2595_0_0j1 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t1
private theorem n2595_0_0j2 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t2
private theorem n2595_0_0j3 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t3
private theorem n2595_0_0j5 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t5
private theorem n2595_0_0j6 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2595_0_0v (fun _ => activeSpan124) n2595_0_0t6
private theorem n2595_0_0j7 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t7
private theorem n2595_0_0j8 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t8
private theorem n2595_0_0j9 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2595_0_0v (by simp) n2595_0_0t9
private theorem n2595_0_0j4 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2595_valid endpointValue2596_valid endpointPass2595_4
private theorem n2595_0_0j10 : SpanFeatureComponent (atomOwner ⟨2595,by decide⟩) 124 (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2595_valid endpointValue2596_valid endpointPass2595_10
theorem atomReplay2595 : Numerics.SpanFeatureBounds (atomOwner ⟨2595,by decide⟩) (atomSpan ⟨2595,by decide⟩) (atomLeft ⟨2595,by decide⟩) (atomRight ⟨2595,by decide⟩) := by
  have hs : atomSpan ⟨2595,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2595,by decide⟩ = (⟨1126690223,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2595,by decide⟩ = (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2595_0_0j0
  · exact n2595_0_0j1
  · exact n2595_0_0j2
  · exact n2595_0_0j3
  · exact n2595_0_0j4
  · exact n2595_0_0j5
  · exact n2595_0_0j6
  · exact n2595_0_0j7
  · exact n2595_0_0j8
  · exact n2595_0_0j9
  · exact n2595_0_0j10
private theorem n2596_0_0j0 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t0
private theorem n2596_0_0j1 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t1
private theorem n2596_0_0j2 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t2
private theorem n2596_0_0j3 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t3
private theorem n2596_0_0j5 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t5
private theorem n2596_0_0j6 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2596_0_0v (fun _ => activeSpan124) n2596_0_0t6
private theorem n2596_0_0j7 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t7
private theorem n2596_0_0j8 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t8
private theorem n2596_0_0j9 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2596_0_0v (by simp) n2596_0_0t9
private theorem n2596_0_0j4 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2596_valid endpointValue2597_valid endpointPass2596_4
private theorem n2596_0_0j10 : SpanFeatureComponent (atomOwner ⟨2596,by decide⟩) 124 (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2596_valid endpointValue2597_valid endpointPass2596_10
theorem atomReplay2596 : Numerics.SpanFeatureBounds (atomOwner ⟨2596,by decide⟩) (atomSpan ⟨2596,by decide⟩) (atomLeft ⟨2596,by decide⟩) (atomRight ⟨2596,by decide⟩) := by
  have hs : atomSpan ⟨2596,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2596,by decide⟩ = (⟨3520960379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2596,by decide⟩ = (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2596_0_0j0
  · exact n2596_0_0j1
  · exact n2596_0_0j2
  · exact n2596_0_0j3
  · exact n2596_0_0j4
  · exact n2596_0_0j5
  · exact n2596_0_0j6
  · exact n2596_0_0j7
  · exact n2596_0_0j8
  · exact n2596_0_0j9
  · exact n2596_0_0j10
private theorem n2597_0_0j0 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t0
private theorem n2597_0_0j1 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t1
private theorem n2597_0_0j2 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t2
private theorem n2597_0_0j3 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t3
private theorem n2597_0_0j5 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t5
private theorem n2597_0_0j6 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2597_0_0v (fun _ => activeSpan124) n2597_0_0t6
private theorem n2597_0_0j7 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t7
private theorem n2597_0_0j8 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t8
private theorem n2597_0_0j9 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2597_0_0v (by simp) n2597_0_0t9
private theorem n2597_0_0j4 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2597_valid endpointValue2598_valid endpointPass2597_4
private theorem n2597_0_0j10 : SpanFeatureComponent (atomOwner ⟨2597,by decide⟩) 124 (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) (⟨17605337,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2597_valid endpointValue2598_valid endpointPass2597_10
theorem atomReplay2597 : Numerics.SpanFeatureBounds (atomOwner ⟨2597,by decide⟩) (atomSpan ⟨2597,by decide⟩) (atomLeft ⟨2597,by decide⟩) (atomRight ⟨2597,by decide⟩) := by
  have hs : atomSpan ⟨2597,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2597,by decide⟩ = (⟨1043263367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2597,by decide⟩ = (⟨17605337,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2597_0_0j0
  · exact n2597_0_0j1
  · exact n2597_0_0j2
  · exact n2597_0_0j3
  · exact n2597_0_0j4
  · exact n2597_0_0j5
  · exact n2597_0_0j6
  · exact n2597_0_0j7
  · exact n2597_0_0j8
  · exact n2597_0_0j9
  · exact n2597_0_0j10
private theorem n2598_0_0j0 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t0
private theorem n2598_0_0j1 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t1
private theorem n2598_0_0j2 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t2
private theorem n2598_0_0j3 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t3
private theorem n2598_0_0j5 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t5
private theorem n2598_0_0j6 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2598_0_0v (fun _ => activeSpan124) n2598_0_0t6
private theorem n2598_0_0j7 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t7
private theorem n2598_0_0j8 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t8
private theorem n2598_0_0j9 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2598_0_0v (by simp) n2598_0_0t9
private theorem n2598_0_0j4 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2598_valid endpointValue2599_valid endpointPass2598_4
private theorem n2598_0_0j10 : SpanFeatureComponent (atomOwner ⟨2598,by decide⟩) 124 (⟨17605337,28311552,by decide,by decide⟩ : ℚ) (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2598_valid endpointValue2599_valid endpointPass2598_10
theorem atomReplay2598 : Numerics.SpanFeatureBounds (atomOwner ⟨2598,by decide⟩) (atomSpan ⟨2598,by decide⟩) (atomLeft ⟨2598,by decide⟩) (atomRight ⟨2598,by decide⟩) := by
  have hs : atomSpan ⟨2598,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2598,by decide⟩ = (⟨17605337,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2598,by decide⟩ = (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2598_0_0j0
  · exact n2598_0_0j1
  · exact n2598_0_0j2
  · exact n2598_0_0j3
  · exact n2598_0_0j4
  · exact n2598_0_0j5
  · exact n2598_0_0j6
  · exact n2598_0_0j7
  · exact n2598_0_0j8
  · exact n2598_0_0j9
  · exact n2598_0_0j10
private theorem n2599_0_0j0 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t0
private theorem n2599_0_0j1 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t1
private theorem n2599_0_0j2 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t2
private theorem n2599_0_0j3 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t3
private theorem n2599_0_0j5 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t5
private theorem n2599_0_0j6 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2599_0_0v (fun _ => activeSpan124) n2599_0_0t6
private theorem n2599_0_0j7 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t7
private theorem n2599_0_0j8 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t8
private theorem n2599_0_0j9 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2599_0_0v (by simp) n2599_0_0t9
private theorem n2599_0_0j4 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2599_valid endpointValue2600_valid endpointPass2599_4
private theorem n2599_0_0j10 : SpanFeatureComponent (atomOwner ⟨2599,by decide⟩) 124 (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) (⟨5216555,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2599_valid endpointValue2600_valid endpointPass2599_10
theorem atomReplay2599 : Numerics.SpanFeatureBounds (atomOwner ⟨2599,by decide⟩) (atomSpan ⟨2599,by decide⟩) (atomLeft ⟨2599,by decide⟩) (atomRight ⟨2599,by decide⟩) := by
  have hs : atomSpan ⟨2599,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2599,by decide⟩ = (⟨28168967899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2599,by decide⟩ = (⟨5216555,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2599_0_0j0
  · exact n2599_0_0j1
  · exact n2599_0_0j2
  · exact n2599_0_0j3
  · exact n2599_0_0j4
  · exact n2599_0_0j5
  · exact n2599_0_0j6
  · exact n2599_0_0j7
  · exact n2599_0_0j8
  · exact n2599_0_0j9
  · exact n2599_0_0j10
private theorem n2600_0_0j0 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t0
private theorem n2600_0_0j1 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t1
private theorem n2600_0_0j2 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t2
private theorem n2600_0_0j3 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t3
private theorem n2600_0_0j5 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t5
private theorem n2600_0_0j6 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2600_0_0v (fun _ => activeSpan124) n2600_0_0t6
private theorem n2600_0_0j7 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t7
private theorem n2600_0_0j8 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t8
private theorem n2600_0_0j9 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2600_0_0v (by simp) n2600_0_0t9
private theorem n2600_0_0j4 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2600_valid endpointValue2601_valid endpointPass2600_4
private theorem n2600_0_0j10 : SpanFeatureComponent (atomOwner ⟨2600,by decide⟩) 124 (⟨5216555,8388608,by decide,by decide⟩ : ℚ) (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2600_valid endpointValue2601_valid endpointPass2600_10
theorem atomReplay2600 : Numerics.SpanFeatureBounds (atomOwner ⟨2600,by decide⟩) (atomSpan ⟨2600,by decide⟩) (atomLeft ⟨2600,by decide⟩) (atomRight ⟨2600,by decide⟩) := by
  have hs : atomSpan ⟨2600,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2600,by decide⟩ = (⟨5216555,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2600,by decide⟩ = (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2600_0_0j0
  · exact n2600_0_0j1
  · exact n2600_0_0j2
  · exact n2600_0_0j3
  · exact n2600_0_0j4
  · exact n2600_0_0j5
  · exact n2600_0_0j6
  · exact n2600_0_0j7
  · exact n2600_0_0j8
  · exact n2600_0_0j9
  · exact n2600_0_0j10
private theorem n2601_0_0j0 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t0
private theorem n2601_0_0j1 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t1
private theorem n2601_0_0j2 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t2
private theorem n2601_0_0j3 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t3
private theorem n2601_0_0j5 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t5
private theorem n2601_0_0j6 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2601_0_0v (fun _ => activeSpan124) n2601_0_0t6
private theorem n2601_0_0j7 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t7
private theorem n2601_0_0j8 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t8
private theorem n2601_0_0j9 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2601_0_0v (by simp) n2601_0_0t9
private theorem n2601_0_0j4 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2601_valid endpointValue2602_valid endpointPass2601_4
private theorem n2601_0_0j10 : SpanFeatureComponent (atomOwner ⟨2601,by decide⟩) 124 (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) (⟨107461,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2601_valid endpointValue2602_valid endpointPass2601_10
theorem atomReplay2601 : Numerics.SpanFeatureBounds (atomOwner ⟨2601,by decide⟩) (atomSpan ⟨2601,by decide⟩) (atomLeft ⟨2601,by decide⟩) (atomRight ⟨2601,by decide⟩) := by
  have hs : atomSpan ⟨2601,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2601,by decide⟩ = (⟨28169826497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2601,by decide⟩ = (⟨107461,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2601_0_0j0
  · exact n2601_0_0j1
  · exact n2601_0_0j2
  · exact n2601_0_0j3
  · exact n2601_0_0j4
  · exact n2601_0_0j5
  · exact n2601_0_0j6
  · exact n2601_0_0j7
  · exact n2601_0_0j8
  · exact n2601_0_0j9
  · exact n2601_0_0j10
private theorem n2602_0_0j0 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t0
private theorem n2602_0_0j1 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t1
private theorem n2602_0_0j2 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t2
private theorem n2602_0_0j3 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t3
private theorem n2602_0_0j5 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t5
private theorem n2602_0_0j6 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2602_0_0v (fun _ => activeSpan124) n2602_0_0t6
private theorem n2602_0_0j7 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t7
private theorem n2602_0_0j8 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t8
private theorem n2602_0_0j9 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2602_0_0v (by simp) n2602_0_0t9
private theorem n2602_0_0j4 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2602_valid endpointValue2603_valid endpointPass2602_4
private theorem n2602_0_0j10 : SpanFeatureComponent (atomOwner ⟨2602,by decide⟩) 124 (⟨107461,172800,by decide,by decide⟩ : ℚ) (⟨208671753,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2602_valid endpointValue2603_valid endpointPass2602_10
theorem atomReplay2602 : Numerics.SpanFeatureBounds (atomOwner ⟨2602,by decide⟩) (atomSpan ⟨2602,by decide⟩) (atomLeft ⟨2602,by decide⟩) (atomRight ⟨2602,by decide⟩) := by
  have hs : atomSpan ⟨2602,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2602,by decide⟩ = (⟨107461,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2602,by decide⟩ = (⟨208671753,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2602_0_0j0
  · exact n2602_0_0j1
  · exact n2602_0_0j2
  · exact n2602_0_0j3
  · exact n2602_0_0j4
  · exact n2602_0_0j5
  · exact n2602_0_0j6
  · exact n2602_0_0j7
  · exact n2602_0_0j8
  · exact n2602_0_0j9
  · exact n2602_0_0j10
private theorem n2603_0_0j0 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t0
private theorem n2603_0_0j1 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t1
private theorem n2603_0_0j2 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t2
private theorem n2603_0_0j3 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t3
private theorem n2603_0_0j5 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t5
private theorem n2603_0_0j6 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2603_0_0v (fun _ => activeSpan124) n2603_0_0t6
private theorem n2603_0_0j7 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t7
private theorem n2603_0_0j8 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t8
private theorem n2603_0_0j9 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2603_0_0v (by simp) n2603_0_0t9
private theorem n2603_0_0j4 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2603_valid endpointValue2604_valid endpointPass2603_4
private theorem n2603_0_0j10 : SpanFeatureComponent (atomOwner ⟨2603,by decide⟩) 124 (⟨208671753,335544320,by decide,by decide⟩ : ℚ) (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2603_valid endpointValue2604_valid endpointPass2603_10
theorem atomReplay2603 : Numerics.SpanFeatureBounds (atomOwner ⟨2603,by decide⟩) (atomSpan ⟨2603,by decide⟩) (atomLeft ⟨2603,by decide⟩) (atomRight ⟨2603,by decide⟩) := by
  have hs : atomSpan ⟨2603,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2603,by decide⟩ = (⟨208671753,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2603,by decide⟩ = (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2603_0_0j0
  · exact n2603_0_0j1
  · exact n2603_0_0j2
  · exact n2603_0_0j3
  · exact n2603_0_0j4
  · exact n2603_0_0j5
  · exact n2603_0_0j6
  · exact n2603_0_0j7
  · exact n2603_0_0j8
  · exact n2603_0_0j9
  · exact n2603_0_0j10
private theorem n2604_0_0j0 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t0
private theorem n2604_0_0j1 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t1
private theorem n2604_0_0j2 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t2
private theorem n2604_0_0j3 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t3
private theorem n2604_0_0j5 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t5
private theorem n2604_0_0j6 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2604_0_0v (fun _ => activeSpan124) n2604_0_0t6
private theorem n2604_0_0j7 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t7
private theorem n2604_0_0j8 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t8
private theorem n2604_0_0j9 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2604_0_0v (by simp) n2604_0_0t9
private theorem n2604_0_0j4 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2604_valid endpointValue2605_valid endpointPass2604_4
private theorem n2604_0_0j10 : SpanFeatureComponent (atomOwner ⟨2604,by decide⟩) 124 (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2604_valid endpointValue2605_valid endpointPass2604_10
theorem atomReplay2604 : Numerics.SpanFeatureBounds (atomOwner ⟨2604,by decide⟩) (atomSpan ⟨2604,by decide⟩) (atomLeft ⟨2604,by decide⟩) (atomRight ⟨2604,by decide⟩) := by
  have hs : atomSpan ⟨2604,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2604,by decide⟩ = (⟨3521389663,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2604,by decide⟩ = (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2604_0_0j0
  · exact n2604_0_0j1
  · exact n2604_0_0j2
  · exact n2604_0_0j3
  · exact n2604_0_0j4
  · exact n2604_0_0j5
  · exact n2604_0_0j6
  · exact n2604_0_0j7
  · exact n2604_0_0j8
  · exact n2604_0_0j9
  · exact n2604_0_0j10
private theorem n2605_0_0j0 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t0
private theorem n2605_0_0j1 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t1
private theorem n2605_0_0j2 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t2
private theorem n2605_0_0j3 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t3
private theorem n2605_0_0j5 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t5
private theorem n2605_0_0j6 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2605_0_0v (fun _ => activeSpan124) n2605_0_0t6
private theorem n2605_0_0j7 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t7
private theorem n2605_0_0j8 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t8
private theorem n2605_0_0j9 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2605_0_0v (by simp) n2605_0_0t9
private theorem n2605_0_0j4 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2605_valid endpointValue2606_valid endpointPass2605_4
private theorem n2605_0_0j10 : SpanFeatureComponent (atomOwner ⟨2605,by decide⟩) 124 (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) (⟨16303229,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2605_valid endpointValue2606_valid endpointPass2605_10
theorem atomReplay2605 : Numerics.SpanFeatureBounds (atomOwner ⟨2605,by decide⟩) (atomSpan ⟨2605,by decide⟩) (atomLeft ⟨2605,by decide⟩) (atomRight ⟨2605,by decide⟩) := by
  have hs : atomSpan ⟨2605,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2605,by decide⟩ = (⟨1126861933,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2605,by decide⟩ = (⟨16303229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2605_0_0j0
  · exact n2605_0_0j1
  · exact n2605_0_0j2
  · exact n2605_0_0j3
  · exact n2605_0_0j4
  · exact n2605_0_0j5
  · exact n2605_0_0j6
  · exact n2605_0_0j7
  · exact n2605_0_0j8
  · exact n2605_0_0j9
  · exact n2605_0_0j10
private theorem n2606_0_0j0 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t0
private theorem n2606_0_0j1 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t1
private theorem n2606_0_0j2 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t2
private theorem n2606_0_0j3 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t3
private theorem n2606_0_0j5 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t5
private theorem n2606_0_0j6 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2606_0_0v (fun _ => activeSpan124) n2606_0_0t6
private theorem n2606_0_0j7 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t7
private theorem n2606_0_0j8 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t8
private theorem n2606_0_0j9 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2606_0_0v (by simp) n2606_0_0t9
private theorem n2606_0_0j4 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2606_valid endpointValue2607_valid endpointPass2606_4
private theorem n2606_0_0j10 : SpanFeatureComponent (atomOwner ⟨2606,by decide⟩) 124 (⟨16303229,26214400,by decide,by decide⟩ : ℚ) (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2606_valid endpointValue2607_valid endpointPass2606_10
theorem atomReplay2606 : Numerics.SpanFeatureBounds (atomOwner ⟨2606,by decide⟩) (atomSpan ⟨2606,by decide⟩) (atomLeft ⟨2606,by decide⟩) (atomRight ⟨2606,by decide⟩) := by
  have hs : atomSpan ⟨2606,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2606,by decide⟩ = (⟨16303229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2606,by decide⟩ = (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2606_0_0j0
  · exact n2606_0_0j1
  · exact n2606_0_0j2
  · exact n2606_0_0j3
  · exact n2606_0_0j4
  · exact n2606_0_0j5
  · exact n2606_0_0j6
  · exact n2606_0_0j7
  · exact n2606_0_0j8
  · exact n2606_0_0j9
  · exact n2606_0_0j10
private theorem n2607_0_0j0 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t0
private theorem n2607_0_0j1 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t1
private theorem n2607_0_0j2 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t2
private theorem n2607_0_0j3 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t3
private theorem n2607_0_0j5 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t5
private theorem n2607_0_0j6 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2607_0_0v (fun _ => activeSpan124) n2607_0_0t6
private theorem n2607_0_0j7 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t7
private theorem n2607_0_0j8 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t8
private theorem n2607_0_0j9 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2607_0_0v (by simp) n2607_0_0t9
private theorem n2607_0_0j4 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2607_valid endpointValue2608_valid endpointPass2607_4
private theorem n2607_0_0j10 : SpanFeatureComponent (atomOwner ⟨2607,by decide⟩) 124 (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2607_valid endpointValue2608_valid endpointPass2607_10
theorem atomReplay2607 : Numerics.SpanFeatureBounds (atomOwner ⟨2607,by decide⟩) (atomSpan ⟨2607,by decide⟩) (atomLeft ⟨2607,by decide⟩) (atomRight ⟨2607,by decide⟩) := by
  have hs : atomSpan ⟨2607,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2607,by decide⟩ = (⟨28172411459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2607,by decide⟩ = (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2607_0_0j0
  · exact n2607_0_0j1
  · exact n2607_0_0j2
  · exact n2607_0_0j3
  · exact n2607_0_0j4
  · exact n2607_0_0j5
  · exact n2607_0_0j6
  · exact n2607_0_0j7
  · exact n2607_0_0j8
  · exact n2607_0_0j9
  · exact n2607_0_0j10
private theorem n2608_0_0j0 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t0
private theorem n2608_0_0j1 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t1
private theorem n2608_0_0j2 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t2
private theorem n2608_0_0j3 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t3
private theorem n2608_0_0j5 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t5
private theorem n2608_0_0j6 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2608_0_0v (fun _ => activeSpan124) n2608_0_0t6
private theorem n2608_0_0j7 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t7
private theorem n2608_0_0j8 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t8
private theorem n2608_0_0j9 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2608_0_0v (by simp) n2608_0_0t9
private theorem n2608_0_0j4 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2608_valid endpointValue2609_valid endpointPass2608_4
private theorem n2608_0_0j10 : SpanFeatureComponent (atomOwner ⟨2608,by decide⟩) 124 (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2608_valid endpointValue2609_valid endpointPass2608_10
theorem atomReplay2608 : Numerics.SpanFeatureBounds (atomOwner ⟨2608,by decide⟩) (atomSpan ⟨2608,by decide⟩) (atomLeft ⟨2608,by decide⟩) (atomRight ⟨2608,by decide⟩) := by
  have hs : atomSpan ⟨2608,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2608,by decide⟩ = (⟨704321089,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2608,by decide⟩ = (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2608_0_0j0
  · exact n2608_0_0j1
  · exact n2608_0_0j2
  · exact n2608_0_0j3
  · exact n2608_0_0j4
  · exact n2608_0_0j5
  · exact n2608_0_0j6
  · exact n2608_0_0j7
  · exact n2608_0_0j8
  · exact n2608_0_0j9
  · exact n2608_0_0j10
private theorem n2609_0_0j0 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t0
private theorem n2609_0_0j1 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t1
private theorem n2609_0_0j2 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t2
private theorem n2609_0_0j3 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t3
private theorem n2609_0_0j5 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t5
private theorem n2609_0_0j6 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2609_0_0v (fun _ => activeSpan124) n2609_0_0t6
private theorem n2609_0_0j7 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t7
private theorem n2609_0_0j8 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t8
private theorem n2609_0_0j9 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2609_0_0v (by simp) n2609_0_0t9
private theorem n2609_0_0j4 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2609_valid endpointValue2610_valid endpointPass2609_4
private theorem n2609_0_0j10 : SpanFeatureComponent (atomOwner ⟨2609,by decide⟩) 124 (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) (⟨2201071,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2609_valid endpointValue2610_valid endpointPass2609_10
theorem atomReplay2609 : Numerics.SpanFeatureBounds (atomOwner ⟨2609,by decide⟩) (atomSpan ⟨2609,by decide⟩) (atomLeft ⟨2609,by decide⟩) (atomRight ⟨2609,by decide⟩) := by
  have hs : atomSpan ⟨2609,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2609,by decide⟩ = (⟨1043454667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2609,by decide⟩ = (⟨2201071,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2609_0_0j0
  · exact n2609_0_0j1
  · exact n2609_0_0j2
  · exact n2609_0_0j3
  · exact n2609_0_0j4
  · exact n2609_0_0j5
  · exact n2609_0_0j6
  · exact n2609_0_0j7
  · exact n2609_0_0j8
  · exact n2609_0_0j9
  · exact n2609_0_0j10
private theorem n2610_0_0j0 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t0
private theorem n2610_0_0j1 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t1
private theorem n2610_0_0j2 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t2
private theorem n2610_0_0j3 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t3
private theorem n2610_0_0j5 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t5
private theorem n2610_0_0j6 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2610_0_0v (fun _ => activeSpan124) n2610_0_0t6
private theorem n2610_0_0j7 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t7
private theorem n2610_0_0j8 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t8
private theorem n2610_0_0j9 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2610_0_0v (by simp) n2610_0_0t9
private theorem n2610_0_0j4 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2610_valid endpointValue2611_valid endpointPass2610_4
private theorem n2610_0_0j10 : SpanFeatureComponent (atomOwner ⟨2610,by decide⟩) 124 (⟨2201071,3538944,by decide,by decide⟩ : ℚ) (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2610_valid endpointValue2611_valid endpointPass2610_10
theorem atomReplay2610 : Numerics.SpanFeatureBounds (atomOwner ⟨2610,by decide⟩) (atomSpan ⟨2610,by decide⟩) (atomLeft ⟨2610,by decide⟩) (atomRight ⟨2610,by decide⟩) := by
  have hs : atomSpan ⟨2610,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2610,by decide⟩ = (⟨2201071,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2610,by decide⟩ = (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2610_0_0j0
  · exact n2610_0_0j1
  · exact n2610_0_0j2
  · exact n2610_0_0j3
  · exact n2610_0_0j4
  · exact n2610_0_0j5
  · exact n2610_0_0j6
  · exact n2610_0_0j7
  · exact n2610_0_0j8
  · exact n2610_0_0j9
  · exact n2610_0_0j10
private theorem n2611_0_0j0 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t0
private theorem n2611_0_0j1 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t1
private theorem n2611_0_0j2 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t2
private theorem n2611_0_0j3 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t3
private theorem n2611_0_0j5 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t5
private theorem n2611_0_0j6 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2611_0_0v (fun _ => activeSpan124) n2611_0_0t6
private theorem n2611_0_0j7 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t7
private theorem n2611_0_0j8 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t8
private theorem n2611_0_0j9 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2611_0_0v (by simp) n2611_0_0t9
private theorem n2611_0_0j4 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2611_valid endpointValue2612_valid endpointPass2611_4
private theorem n2611_0_0j10 : SpanFeatureComponent (atomOwner ⟨2611,by decide⟩) 124 (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) (⟨130437849,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2611_valid endpointValue2612_valid endpointPass2611_10
theorem atomReplay2611 : Numerics.SpanFeatureBounds (atomOwner ⟨2611,by decide⟩) (atomSpan ⟨2611,by decide⟩) (atomLeft ⟨2611,by decide⟩) (atomRight ⟨2611,by decide⟩) := by
  have hs : atomSpan ⟨2611,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2611,by decide⟩ = (⟨28174141927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2611,by decide⟩ = (⟨130437849,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2611_0_0j0
  · exact n2611_0_0j1
  · exact n2611_0_0j2
  · exact n2611_0_0j3
  · exact n2611_0_0j4
  · exact n2611_0_0j5
  · exact n2611_0_0j6
  · exact n2611_0_0j7
  · exact n2611_0_0j8
  · exact n2611_0_0j9
  · exact n2611_0_0j10
private theorem n2612_0_0j0 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t0
private theorem n2612_0_0j1 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t1
private theorem n2612_0_0j2 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t2
private theorem n2612_0_0j3 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t3
private theorem n2612_0_0j5 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t5
private theorem n2612_0_0j6 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2612_0_0v (fun _ => activeSpan124) n2612_0_0t6
private theorem n2612_0_0j7 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t7
private theorem n2612_0_0j8 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t8
private theorem n2612_0_0j9 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2612_0_0v (by simp) n2612_0_0t9
private theorem n2612_0_0j4 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2612_valid endpointValue2613_valid endpointPass2612_4
private theorem n2612_0_0j10 : SpanFeatureComponent (atomOwner ⟨2612,by decide⟩) 124 (⟨130437849,209715200,by decide,by decide⟩ : ℚ) (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2612_valid endpointValue2613_valid endpointPass2612_10
theorem atomReplay2612 : Numerics.SpanFeatureBounds (atomOwner ⟨2612,by decide⟩) (atomSpan ⟨2612,by decide⟩) (atomLeft ⟨2612,by decide⟩) (atomRight ⟨2612,by decide⟩) := by
  have hs : atomSpan ⟨2612,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2612,by decide⟩ = (⟨130437849,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2612,by decide⟩ = (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2612_0_0j0
  · exact n2612_0_0j1
  · exact n2612_0_0j2
  · exact n2612_0_0j3
  · exact n2612_0_0j4
  · exact n2612_0_0j5
  · exact n2612_0_0j6
  · exact n2612_0_0j7
  · exact n2612_0_0j8
  · exact n2612_0_0j9
  · exact n2612_0_0j10
private theorem n2613_0_0j0 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t0
private theorem n2613_0_0j1 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t1
private theorem n2613_0_0j2 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t2
private theorem n2613_0_0j3 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t3
private theorem n2613_0_0j5 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t5
private theorem n2613_0_0j6 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2613_0_0v (fun _ => activeSpan124) n2613_0_0t6
private theorem n2613_0_0j7 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t7
private theorem n2613_0_0j8 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t8
private theorem n2613_0_0j9 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2613_0_0v (by simp) n2613_0_0t9
private theorem n2613_0_0j4 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2613_valid endpointValue2614_valid endpointPass2613_4
private theorem n2613_0_0j10 : SpanFeatureComponent (atomOwner ⟨2613,by decide⟩) 124 (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) (⟨440241301,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2613_valid endpointValue2614_valid endpointPass2613_10
theorem atomReplay2613 : Numerics.SpanFeatureBounds (atomOwner ⟨2613,by decide⟩) (atomSpan ⟨2613,by decide⟩) (atomLeft ⟨2613,by decide⟩) (atomRight ⟨2613,by decide⟩) := by
  have hs : atomSpan ⟨2613,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2613,by decide⟩ = (⟨5635001833,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2613,by decide⟩ = (⟨440241301,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2613_0_0j0
  · exact n2613_0_0j1
  · exact n2613_0_0j2
  · exact n2613_0_0j3
  · exact n2613_0_0j4
  · exact n2613_0_0j5
  · exact n2613_0_0j6
  · exact n2613_0_0j7
  · exact n2613_0_0j8
  · exact n2613_0_0j9
  · exact n2613_0_0j10
private theorem n2614_0_0j0 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t0
private theorem n2614_0_0j1 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t1
private theorem n2614_0_0j2 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t2
private theorem n2614_0_0j3 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t3
private theorem n2614_0_0j5 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t5
private theorem n2614_0_0j6 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2614_0_0v (fun _ => activeSpan124) n2614_0_0t6
private theorem n2614_0_0j7 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t7
private theorem n2614_0_0j8 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t8
private theorem n2614_0_0j9 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2614_0_0v (by simp) n2614_0_0t9
private theorem n2614_0_0j4 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2614_valid endpointValue2615_valid endpointPass2614_4
private theorem n2614_0_0j10 : SpanFeatureComponent (atomOwner ⟨2614,by decide⟩) 124 (⟨440241301,707788800,by decide,by decide⟩ : ℚ) (⟨41742041,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2614_valid endpointValue2615_valid endpointPass2614_10
theorem atomReplay2614 : Numerics.SpanFeatureBounds (atomOwner ⟨2614,by decide⟩) (atomSpan ⟨2614,by decide⟩) (atomLeft ⟨2614,by decide⟩) (atomRight ⟨2614,by decide⟩) := by
  have hs : atomSpan ⟨2614,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2614,by decide⟩ = (⟨440241301,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2614,by decide⟩ = (⟨41742041,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2614_0_0j0
  · exact n2614_0_0j1
  · exact n2614_0_0j2
  · exact n2614_0_0j3
  · exact n2614_0_0j4
  · exact n2614_0_0j5
  · exact n2614_0_0j6
  · exact n2614_0_0j7
  · exact n2614_0_0j8
  · exact n2614_0_0j9
  · exact n2614_0_0j10
private theorem n2615_0_0j0 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t0
private theorem n2615_0_0j1 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t1
private theorem n2615_0_0j2 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t2
private theorem n2615_0_0j3 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t3
private theorem n2615_0_0j5 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t5
private theorem n2615_0_0j6 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2615_0_0v (fun _ => activeSpan124) n2615_0_0t6
private theorem n2615_0_0j7 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t7
private theorem n2615_0_0j8 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t8
private theorem n2615_0_0j9 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2615_0_0v (by simp) n2615_0_0t9
private theorem n2615_0_0j4 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2615_valid endpointValue2616_valid endpointPass2615_4
private theorem n2615_0_0j10 : SpanFeatureComponent (atomOwner ⟨2615,by decide⟩) 124 (⟨41742041,67108864,by decide,by decide⟩ : ℚ) (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2615_valid endpointValue2616_valid endpointPass2615_10
theorem atomReplay2615 : Numerics.SpanFeatureBounds (atomOwner ⟨2615,by decide⟩) (atomSpan ⟨2615,by decide⟩) (atomLeft ⟨2615,by decide⟩) (atomRight ⟨2615,by decide⟩) := by
  have hs : atomSpan ⟨2615,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2615,by decide⟩ = (⟨41742041,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2615,by decide⟩ = (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2615_0_0j0
  · exact n2615_0_0j1
  · exact n2615_0_0j2
  · exact n2615_0_0j3
  · exact n2615_0_0j4
  · exact n2615_0_0j5
  · exact n2615_0_0j6
  · exact n2615_0_0j7
  · exact n2615_0_0j8
  · exact n2615_0_0j9
  · exact n2615_0_0j10
private theorem n2616_0_0j0 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t0
private theorem n2616_0_0j1 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t1
private theorem n2616_0_0j2 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t2
private theorem n2616_0_0j3 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t3
private theorem n2616_0_0j5 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t5
private theorem n2616_0_0j6 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2616_0_0v (fun _ => activeSpan124) n2616_0_0t6
private theorem n2616_0_0j7 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t7
private theorem n2616_0_0j8 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t8
private theorem n2616_0_0j9 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2616_0_0v (by simp) n2616_0_0t9
private theorem n2616_0_0j4 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2616_valid endpointValue2617_valid endpointPass2616_4
private theorem n2616_0_0j10 : SpanFeatureComponent (atomOwner ⟨2616,by decide⟩) 124 (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2616_valid endpointValue2617_valid endpointPass2616_10
theorem atomReplay2616 : Numerics.SpanFeatureBounds (atomOwner ⟨2616,by decide⟩) (atomSpan ⟨2616,by decide⟩) (atomLeft ⟨2616,by decide⟩) (atomRight ⟨2616,by decide⟩) := by
  have hs : atomSpan ⟨2616,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2616,by decide⟩ = (⟨3522039049,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2616,by decide⟩ = (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2616_0_0j0
  · exact n2616_0_0j1
  · exact n2616_0_0j2
  · exact n2616_0_0j3
  · exact n2616_0_0j4
  · exact n2616_0_0j5
  · exact n2616_0_0j6
  · exact n2616_0_0j7
  · exact n2616_0_0j8
  · exact n2616_0_0j9
  · exact n2616_0_0j10
private theorem n2617_0_0j0 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t0
private theorem n2617_0_0j1 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t1
private theorem n2617_0_0j2 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t2
private theorem n2617_0_0j3 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t3
private theorem n2617_0_0j5 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t5
private theorem n2617_0_0j6 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2617_0_0v (fun _ => activeSpan124) n2617_0_0t6
private theorem n2617_0_0j7 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t7
private theorem n2617_0_0j8 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t8
private theorem n2617_0_0j9 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2617_0_0v (by simp) n2617_0_0t9
private theorem n2617_0_0j4 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2617_valid endpointValue2618_valid endpointPass2617_4
private theorem n2617_0_0j10 : SpanFeatureComponent (atomOwner ⟨2617,by decide⟩) 124 (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) (⟨50957,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2617_valid endpointValue2618_valid endpointPass2617_10
theorem atomReplay2617 : Numerics.SpanFeatureBounds (atomOwner ⟨2617,by decide⟩) (atomSpan ⟨2617,by decide⟩) (atomLeft ⟨2617,by decide⟩) (atomRight ⟨2617,by decide⟩) := by
  have hs : atomSpan ⟨2617,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2617,by decide⟩ = (⟨28176747409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2617,by decide⟩ = (⟨50957,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2617_0_0j0
  · exact n2617_0_0j1
  · exact n2617_0_0j2
  · exact n2617_0_0j3
  · exact n2617_0_0j4
  · exact n2617_0_0j5
  · exact n2617_0_0j6
  · exact n2617_0_0j7
  · exact n2617_0_0j8
  · exact n2617_0_0j9
  · exact n2617_0_0j10
private theorem n2618_0_0j0 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t0
private theorem n2618_0_0j1 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t1
private theorem n2618_0_0j2 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t2
private theorem n2618_0_0j3 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t3
private theorem n2618_0_0j5 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t5
private theorem n2618_0_0j6 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2618_0_0v (fun _ => activeSpan124) n2618_0_0t6
private theorem n2618_0_0j7 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t7
private theorem n2618_0_0j8 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t8
private theorem n2618_0_0j9 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2618_0_0v (by simp) n2618_0_0t9
private theorem n2618_0_0j4 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2618_valid endpointValue2619_valid endpointPass2618_4
private theorem n2618_0_0j10 : SpanFeatureComponent (atomOwner ⟨2618,by decide⟩) 124 (⟨50957,81920,by decide,by decide⟩ : ℚ) (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2618_valid endpointValue2619_valid endpointPass2618_10
theorem atomReplay2618 : Numerics.SpanFeatureBounds (atomOwner ⟨2618,by decide⟩) (atomSpan ⟨2618,by decide⟩) (atomLeft ⟨2618,by decide⟩) (atomRight ⟨2618,by decide⟩) := by
  have hs : atomSpan ⟨2618,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2618,by decide⟩ = (⟨50957,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2618,by decide⟩ = (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2618_0_0j0
  · exact n2618_0_0j1
  · exact n2618_0_0j2
  · exact n2618_0_0j3
  · exact n2618_0_0j4
  · exact n2618_0_0j5
  · exact n2618_0_0j6
  · exact n2618_0_0j7
  · exact n2618_0_0j8
  · exact n2618_0_0j9
  · exact n2618_0_0j10
private theorem n2619_0_0j0 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t0
private theorem n2619_0_0j1 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t1
private theorem n2619_0_0j2 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t2
private theorem n2619_0_0j3 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t3
private theorem n2619_0_0j5 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t5
private theorem n2619_0_0j6 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2619_0_0v (fun _ => activeSpan124) n2619_0_0t6
private theorem n2619_0_0j7 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t7
private theorem n2619_0_0j8 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t8
private theorem n2619_0_0j9 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2619_0_0v (by simp) n2619_0_0t9
private theorem n2619_0_0j4 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2619_valid endpointValue2620_valid endpointPass2619_4
private theorem n2619_0_0j10 : SpanFeatureComponent (atomOwner ⟨2619,by decide⟩) 124 (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) (⟨140890271,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2619_valid endpointValue2620_valid endpointPass2619_10
theorem atomReplay2619 : Numerics.SpanFeatureBounds (atomOwner ⟨2619,by decide⟩) (atomSpan ⟨2619,by decide⟩) (atomLeft ⟨2619,by decide⟩) (atomRight ⟨2619,by decide⟩) := by
  have hs : atomSpan ⟨2619,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2619,by decide⟩ = (⟨28177618319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2619,by decide⟩ = (⟨140890271,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2619_0_0j0
  · exact n2619_0_0j1
  · exact n2619_0_0j2
  · exact n2619_0_0j3
  · exact n2619_0_0j4
  · exact n2619_0_0j5
  · exact n2619_0_0j6
  · exact n2619_0_0j7
  · exact n2619_0_0j8
  · exact n2619_0_0j9
  · exact n2619_0_0j10
private theorem n2620_0_0j0 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t0
private theorem n2620_0_0j1 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t1
private theorem n2620_0_0j2 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t2
private theorem n2620_0_0j3 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t3
private theorem n2620_0_0j5 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t5
private theorem n2620_0_0j6 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2620_0_0v (fun _ => activeSpan124) n2620_0_0t6
private theorem n2620_0_0j7 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t7
private theorem n2620_0_0j8 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t8
private theorem n2620_0_0j9 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2620_0_0v (by simp) n2620_0_0t9
private theorem n2620_0_0j4 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2620_valid endpointValue2621_valid endpointPass2620_4
private theorem n2620_0_0j10 : SpanFeatureComponent (atomOwner ⟨2620,by decide⟩) 124 (⟨140890271,226492416,by decide,by decide⟩ : ℚ) (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2620_valid endpointValue2621_valid endpointPass2620_10
theorem atomReplay2620 : Numerics.SpanFeatureBounds (atomOwner ⟨2620,by decide⟩) (atomSpan ⟨2620,by decide⟩) (atomLeft ⟨2620,by decide⟩) (atomRight ⟨2620,by decide⟩) := by
  have hs : atomSpan ⟨2620,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2620,by decide⟩ = (⟨140890271,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2620,by decide⟩ = (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2620_0_0j0
  · exact n2620_0_0j1
  · exact n2620_0_0j2
  · exact n2620_0_0j3
  · exact n2620_0_0j4
  · exact n2620_0_0j5
  · exact n2620_0_0j6
  · exact n2620_0_0j7
  · exact n2620_0_0j8
  · exact n2620_0_0j9
  · exact n2620_0_0j10
private theorem n2621_0_0j0 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t0
private theorem n2621_0_0j1 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t1
private theorem n2621_0_0j2 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t2
private theorem n2621_0_0j3 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t3
private theorem n2621_0_0j5 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t5
private theorem n2621_0_0j6 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2621_0_0v (fun _ => activeSpan124) n2621_0_0t6
private theorem n2621_0_0j7 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t7
private theorem n2621_0_0j8 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t8
private theorem n2621_0_0j9 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2621_0_0v (by simp) n2621_0_0t9
private theorem n2621_0_0j4 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2621_valid endpointValue2622_valid endpointPass2621_4
private theorem n2621_0_0j10 : SpanFeatureComponent (atomOwner ⟨2621,by decide⟩) 124 (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) (⟨440295731,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2621_valid endpointValue2622_valid endpointPass2621_10
theorem atomReplay2621 : Numerics.SpanFeatureBounds (atomOwner ⟨2621,by decide⟩) (atomSpan ⟨2621,by decide⟩) (atomLeft ⟨2621,by decide⟩) (atomRight ⟨2621,by decide⟩) := by
  have hs : atomSpan ⟨2621,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2621,by decide⟩ = (⟨1043647791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2621,by decide⟩ = (⟨440295731,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2621_0_0j0
  · exact n2621_0_0j1
  · exact n2621_0_0j2
  · exact n2621_0_0j3
  · exact n2621_0_0j4
  · exact n2621_0_0j5
  · exact n2621_0_0j6
  · exact n2621_0_0j7
  · exact n2621_0_0j8
  · exact n2621_0_0j9
  · exact n2621_0_0j10
private theorem n2622_0_0j0 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t0
private theorem n2622_0_0j1 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t1
private theorem n2622_0_0j2 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t2
private theorem n2622_0_0j3 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t3
private theorem n2622_0_0j5 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t5
private theorem n2622_0_0j6 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2622_0_0v (fun _ => activeSpan124) n2622_0_0t6
private theorem n2622_0_0j7 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t7
private theorem n2622_0_0j8 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t8
private theorem n2622_0_0j9 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2622_0_0v (by simp) n2622_0_0t9
private theorem n2622_0_0j4 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2622_valid endpointValue2623_valid endpointPass2622_4
private theorem n2622_0_0j10 : SpanFeatureComponent (atomOwner ⟨2622,by decide⟩) 124 (⟨440295731,707788800,by decide,by decide⟩ : ℚ) (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2622_valid endpointValue2623_valid endpointPass2622_10
theorem atomReplay2622 : Numerics.SpanFeatureBounds (atomOwner ⟨2622,by decide⟩) (atomSpan ⟨2622,by decide⟩) (atomLeft ⟨2622,by decide⟩) (atomRight ⟨2622,by decide⟩) := by
  have hs : atomSpan ⟨2622,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2622,by decide⟩ = (⟨440295731,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2622,by decide⟩ = (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2622_0_0j0
  · exact n2622_0_0j1
  · exact n2622_0_0j2
  · exact n2622_0_0j3
  · exact n2622_0_0j4
  · exact n2622_0_0j5
  · exact n2622_0_0j6
  · exact n2622_0_0j7
  · exact n2622_0_0j8
  · exact n2622_0_0j9
  · exact n2622_0_0j10
private theorem n2623_0_0j0 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t0
private theorem n2623_0_0j1 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t1
private theorem n2623_0_0j2 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t2
private theorem n2623_0_0j3 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t3
private theorem n2623_0_0j5 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t5
private theorem n2623_0_0j6 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2623_0_0v (fun _ => activeSpan124) n2623_0_0t6
private theorem n2623_0_0j7 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t7
private theorem n2623_0_0j8 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t8
private theorem n2623_0_0j9 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2623_0_0v (by simp) n2623_0_0t9
private theorem n2623_0_0j4 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2623_valid endpointValue2624_valid endpointPass2623_4
private theorem n2623_0_0j10 : SpanFeatureComponent (atomOwner ⟨2623,by decide⟩) 124 (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) (⟨130462039,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2623_valid endpointValue2624_valid endpointPass2623_10
theorem atomReplay2623 : Numerics.SpanFeatureBounds (atomOwner ⟨2623,by decide⟩) (atomSpan ⟨2623,by decide⟩) (atomLeft ⟨2623,by decide⟩) (atomRight ⟨2623,by decide⟩) := by
  have hs : atomSpan ⟨2623,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2623,by decide⟩ = (⟨1127174539,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2623,by decide⟩ = (⟨130462039,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2623_0_0j0
  · exact n2623_0_0j1
  · exact n2623_0_0j2
  · exact n2623_0_0j3
  · exact n2623_0_0j4
  · exact n2623_0_0j5
  · exact n2623_0_0j6
  · exact n2623_0_0j7
  · exact n2623_0_0j8
  · exact n2623_0_0j9
  · exact n2623_0_0j10

theorem replayPart81 : CoversIndices AtomReplayed 2592 2624 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2592 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2592
  · intro h
    exact atomReplay2593
  · intro h
    exact atomReplay2594
  · intro h
    exact atomReplay2595
  · intro h
    exact atomReplay2596
  · intro h
    exact atomReplay2597
  · intro h
    exact atomReplay2598
  · intro h
    exact atomReplay2599
  · intro h
    exact atomReplay2600
  · intro h
    exact atomReplay2601
  · intro h
    exact atomReplay2602
  · intro h
    exact atomReplay2603
  · intro h
    exact atomReplay2604
  · intro h
    exact atomReplay2605
  · intro h
    exact atomReplay2606
  · intro h
    exact atomReplay2607
  · intro h
    exact atomReplay2608
  · intro h
    exact atomReplay2609
  · intro h
    exact atomReplay2610
  · intro h
    exact atomReplay2611
  · intro h
    exact atomReplay2612
  · intro h
    exact atomReplay2613
  · intro h
    exact atomReplay2614
  · intro h
    exact atomReplay2615
  · intro h
    exact atomReplay2616
  · intro h
    exact atomReplay2617
  · intro h
    exact atomReplay2618
  · intro h
    exact atomReplay2619
  · intro h
    exact atomReplay2620
  · intro h
    exact atomReplay2621
  · intro h
    exact atomReplay2622
  · intro h
    exact atomReplay2623
end Frankl.CertificateFeature
