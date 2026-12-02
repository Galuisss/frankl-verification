import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part136
import Frankl.CertificateFeatureReplay.Part134
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4352_0_0j0 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t0
private theorem n4352_0_0j1 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t1
private theorem n4352_0_0j2 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t2
private theorem n4352_0_0j3 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t3
private theorem n4352_0_0j5 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t5
private theorem n4352_0_0j6 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4352_0_0v (fun _ => activeSpan127) n4352_0_0t6
private theorem n4352_0_0j7 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t7
private theorem n4352_0_0j8 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t8
private theorem n4352_0_0j9 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4352_0_0v (by simp) n4352_0_0t9
private theorem n4352_0_0j4 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4352_valid endpointValue4353_valid endpointPass4352_4
private theorem n4352_0_0j10 : SpanFeatureComponent (atomOwner ⟨4352,by decide⟩) 127 (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) (⟨213256599,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4352_valid endpointValue4353_valid endpointPass4352_10
theorem atomReplay4352 : Numerics.SpanFeatureBounds (atomOwner ⟨4352,by decide⟩) (atomSpan ⟨4352,by decide⟩) (atomLeft ⟨4352,by decide⟩) (atomRight ⟨4352,by decide⟩) := by
  have hs : atomSpan ⟨4352,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4352,by decide⟩ = (⟨3598668881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4352,by decide⟩ = (⟨213256599,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4352_0_0j0
  · exact n4352_0_0j1
  · exact n4352_0_0j2
  · exact n4352_0_0j3
  · exact n4352_0_0j4
  · exact n4352_0_0j5
  · exact n4352_0_0j6
  · exact n4352_0_0j7
  · exact n4352_0_0j8
  · exact n4352_0_0j9
  · exact n4352_0_0j10
private theorem n4353_0_0j0 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t0
private theorem n4353_0_0j1 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t1
private theorem n4353_0_0j2 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t2
private theorem n4353_0_0j3 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t3
private theorem n4353_0_0j5 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t5
private theorem n4353_0_0j6 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4353_0_0v (fun _ => activeSpan127) n4353_0_0t6
private theorem n4353_0_0j7 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t7
private theorem n4353_0_0j8 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t8
private theorem n4353_0_0j9 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4353_0_0v (by simp) n4353_0_0t9
private theorem n4353_0_0j4 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4353_valid endpointValue4354_valid endpointPass4353_4
private theorem n4353_0_0j10 : SpanFeatureComponent (atomOwner ⟨4353,by decide⟩) 127 (⟨213256599,335544320,by decide,by decide⟩ : ℚ) (⟨878599,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4353_valid endpointValue4354_valid endpointPass4353_10
theorem atomReplay4353 : Numerics.SpanFeatureBounds (atomOwner ⟨4353,by decide⟩) (atomSpan ⟨4353,by decide⟩) (atomLeft ⟨4353,by decide⟩) (atomRight ⟨4353,by decide⟩) := by
  have hs : atomSpan ⟨4353,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4353,by decide⟩ = (⟨213256599,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4353,by decide⟩ = (⟨878599,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4353_0_0j0
  · exact n4353_0_0j1
  · exact n4353_0_0j2
  · exact n4353_0_0j3
  · exact n4353_0_0j4
  · exact n4353_0_0j5
  · exact n4353_0_0j6
  · exact n4353_0_0j7
  · exact n4353_0_0j8
  · exact n4353_0_0j9
  · exact n4353_0_0j10
private theorem n4354_0_0j0 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t0
private theorem n4354_0_0j1 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t1
private theorem n4354_0_0j2 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t2
private theorem n4354_0_0j3 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t3
private theorem n4354_0_0j5 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t5
private theorem n4354_0_0j6 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4354_0_0v (fun _ => activeSpan127) n4354_0_0t6
private theorem n4354_0_0j7 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t7
private theorem n4354_0_0j8 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t8
private theorem n4354_0_0j9 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4354_0_0v (by simp) n4354_0_0t9
private theorem n4354_0_0j4 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4354_valid endpointValue4355_valid endpointPass4354_4
private theorem n4354_0_0j10 : SpanFeatureComponent (atomOwner ⟨4354,by decide⟩) 127 (⟨878599,1382400,by decide,by decide⟩ : ℚ) (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4354_valid endpointValue4355_valid endpointPass4354_10
theorem atomReplay4354 : Numerics.SpanFeatureBounds (atomOwner ⟨4354,by decide⟩) (atomSpan ⟨4354,by decide⟩) (atomLeft ⟨4354,by decide⟩) (atomRight ⟨4354,by decide⟩) := by
  have hs : atomSpan ⟨4354,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4354,by decide⟩ = (⟨878599,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4354,by decide⟩ = (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4354_0_0j0
  · exact n4354_0_0j1
  · exact n4354_0_0j2
  · exact n4354_0_0j3
  · exact n4354_0_0j4
  · exact n4354_0_0j5
  · exact n4354_0_0j6
  · exact n4354_0_0j7
  · exact n4354_0_0j8
  · exact n4354_0_0j9
  · exact n4354_0_0j10
private theorem n4355_0_0j0 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t0
private theorem n4355_0_0j1 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t1
private theorem n4355_0_0j2 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t2
private theorem n4355_0_0j3 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t3
private theorem n4355_0_0j5 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t5
private theorem n4355_0_0j6 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4355_0_0v (fun _ => activeSpan127) n4355_0_0t6
private theorem n4355_0_0j7 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t7
private theorem n4355_0_0j8 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t8
private theorem n4355_0_0j9 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4355_0_0v (by simp) n4355_0_0t9
private theorem n4355_0_0j4 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4355_valid endpointValue4356_valid endpointPass4355_4
private theorem n4355_0_0j10 : SpanFeatureComponent (atomOwner ⟨4355,by decide⟩) 127 (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) (⟨133289437,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4355_valid endpointValue4356_valid endpointPass4355_10
theorem atomReplay4355 : Numerics.SpanFeatureBounds (atomOwner ⟨4355,by decide⟩) (atomSpan ⟨4355,by decide⟩) (atomLeft ⟨4355,by decide⟩) (atomRight ⟨4355,by decide⟩) := by
  have hs : atomSpan ⟨4355,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4355,by decide⟩ = (⟨28790224543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4355,by decide⟩ = (⟨133289437,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4355_0_0j0
  · exact n4355_0_0j1
  · exact n4355_0_0j2
  · exact n4355_0_0j3
  · exact n4355_0_0j4
  · exact n4355_0_0j5
  · exact n4355_0_0j6
  · exact n4355_0_0j7
  · exact n4355_0_0j8
  · exact n4355_0_0j9
  · exact n4355_0_0j10
private theorem n4356_0_0j0 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t0
private theorem n4356_0_0j1 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t1
private theorem n4356_0_0j2 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t2
private theorem n4356_0_0j3 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t3
private theorem n4356_0_0j5 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t5
private theorem n4356_0_0j6 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4356_0_0v (fun _ => activeSpan127) n4356_0_0t6
private theorem n4356_0_0j7 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t7
private theorem n4356_0_0j8 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t8
private theorem n4356_0_0j9 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4356_0_0v (by simp) n4356_0_0t9
private theorem n4356_0_0j4 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4356_valid endpointValue4357_valid endpointPass4356_4
private theorem n4356_0_0j10 : SpanFeatureComponent (atomOwner ⟨4356,by decide⟩) 127 (⟨133289437,209715200,by decide,by decide⟩ : ℚ) (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4356_valid endpointValue4357_valid endpointPass4356_10
theorem atomReplay4356 : Numerics.SpanFeatureBounds (atomOwner ⟨4356,by decide⟩) (atomSpan ⟨4356,by decide⟩) (atomLeft ⟨4356,by decide⟩) (atomRight ⟨4356,by decide⟩) := by
  have hs : atomSpan ⟨4356,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4356,by decide⟩ = (⟨133289437,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4356,by decide⟩ = (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4356_0_0j0
  · exact n4356_0_0j1
  · exact n4356_0_0j2
  · exact n4356_0_0j3
  · exact n4356_0_0j4
  · exact n4356_0_0j5
  · exact n4356_0_0j6
  · exact n4356_0_0j7
  · exact n4356_0_0j8
  · exact n4356_0_0j9
  · exact n4356_0_0j10
private theorem n4357_0_0j0 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t0
private theorem n4357_0_0j1 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t1
private theorem n4357_0_0j2 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t2
private theorem n4357_0_0j3 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t3
private theorem n4357_0_0j5 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t5
private theorem n4357_0_0j6 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4357_0_0v (fun _ => activeSpan127) n4357_0_0t6
private theorem n4357_0_0j7 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t7
private theorem n4357_0_0j8 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t8
private theorem n4357_0_0j9 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4357_0_0v (by simp) n4357_0_0t9
private theorem n4357_0_0j4 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4357_valid endpointValue4358_valid endpointPass4357_4
private theorem n4357_0_0j10 : SpanFeatureComponent (atomOwner ⟨4357,by decide⟩) 127 (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) (⟨89972219,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4357_valid endpointValue4358_valid endpointPass4357_10
theorem atomReplay4357 : Numerics.SpanFeatureBounds (atomOwner ⟨4357,by decide⟩) (atomSpan ⟨4357,by decide⟩) (atomLeft ⟨4357,by decide⟩) (atomRight ⟨4357,by decide⟩) := by
  have hs : atomSpan ⟨4357,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4357,by decide⟩ = (⟨28790813573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4357,by decide⟩ = (⟨89972219,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4357_0_0j0
  · exact n4357_0_0j1
  · exact n4357_0_0j2
  · exact n4357_0_0j3
  · exact n4357_0_0j4
  · exact n4357_0_0j5
  · exact n4357_0_0j6
  · exact n4357_0_0j7
  · exact n4357_0_0j8
  · exact n4357_0_0j9
  · exact n4357_0_0j10
private theorem n4358_0_0j0 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t0
private theorem n4358_0_0j1 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t1
private theorem n4358_0_0j2 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t2
private theorem n4358_0_0j3 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t3
private theorem n4358_0_0j5 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t5
private theorem n4358_0_0j6 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4358_0_0v (fun _ => activeSpan127) n4358_0_0t6
private theorem n4358_0_0j7 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t7
private theorem n4358_0_0j8 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t8
private theorem n4358_0_0j9 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4358_0_0v (by simp) n4358_0_0t9
private theorem n4358_0_0j4 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4358_valid endpointValue4359_valid endpointPass4358_4
private theorem n4358_0_0j10 : SpanFeatureComponent (atomOwner ⟨4358,by decide⟩) 127 (⟨89972219,141557760,by decide,by decide⟩ : ℚ) (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4358_valid endpointValue4359_valid endpointPass4358_10
theorem atomReplay4358 : Numerics.SpanFeatureBounds (atomOwner ⟨4358,by decide⟩) (atomSpan ⟨4358,by decide⟩) (atomLeft ⟨4358,by decide⟩) (atomRight ⟨4358,by decide⟩) := by
  have hs : atomSpan ⟨4358,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4358,by decide⟩ = (⟨89972219,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4358,by decide⟩ = (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4358_0_0j0
  · exact n4358_0_0j1
  · exact n4358_0_0j2
  · exact n4358_0_0j3
  · exact n4358_0_0j4
  · exact n4358_0_0j5
  · exact n4358_0_0j6
  · exact n4358_0_0j7
  · exact n4358_0_0j8
  · exact n4358_0_0j9
  · exact n4358_0_0j10
private theorem n4359_0_0j0 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t0
private theorem n4359_0_0j1 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t1
private theorem n4359_0_0j2 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t2
private theorem n4359_0_0j3 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t3
private theorem n4359_0_0j5 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t5
private theorem n4359_0_0j6 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4359_0_0v (fun _ => activeSpan127) n4359_0_0t6
private theorem n4359_0_0j7 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t7
private theorem n4359_0_0j8 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t8
private theorem n4359_0_0j9 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4359_0_0v (by simp) n4359_0_0t9
private theorem n4359_0_0j4 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4359_valid endpointValue4360_valid endpointPass4359_4
private theorem n4359_0_0j10 : SpanFeatureComponent (atomOwner ⟨4359,by decide⟩) 127 (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4359_valid endpointValue4360_valid endpointPass4359_10
theorem atomReplay4359 : Numerics.SpanFeatureBounds (atomOwner ⟨4359,by decide⟩) (atomSpan ⟨4359,by decide⟩) (atomLeft ⟨4359,by decide⟩) (atomRight ⟨4359,by decide⟩) := by
  have hs : atomSpan ⟨4359,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4359,by decide⟩ = (⟨1066348441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4359,by decide⟩ = (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4359_0_0j0
  · exact n4359_0_0j1
  · exact n4359_0_0j2
  · exact n4359_0_0j3
  · exact n4359_0_0j4
  · exact n4359_0_0j5
  · exact n4359_0_0j6
  · exact n4359_0_0j7
  · exact n4359_0_0j8
  · exact n4359_0_0j9
  · exact n4359_0_0j10
private theorem n4360_0_0j0 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t0
private theorem n4360_0_0j1 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t1
private theorem n4360_0_0j2 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t2
private theorem n4360_0_0j3 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t3
private theorem n4360_0_0j5 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t5
private theorem n4360_0_0j6 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4360_0_0v (fun _ => activeSpan127) n4360_0_0t6
private theorem n4360_0_0j7 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t7
private theorem n4360_0_0j8 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t8
private theorem n4360_0_0j9 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4360_0_0v (by simp) n4360_0_0t9
private theorem n4360_0_0j4 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4360_valid endpointValue4361_valid endpointPass4360_4
private theorem n4360_0_0j10 : SpanFeatureComponent (atomOwner ⟨4360,by decide⟩) 127 (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4360_valid endpointValue4361_valid endpointPass4360_10
theorem atomReplay4360 : Numerics.SpanFeatureBounds (atomOwner ⟨4360,by decide⟩) (atomSpan ⟨4360,by decide⟩) (atomLeft ⟨4360,by decide⟩) (atomRight ⟨4360,by decide⟩) := by
  have hs : atomSpan ⟨4360,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4360,by decide⟩ = (⟨3598963381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4360,by decide⟩ = (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4360_0_0j0
  · exact n4360_0_0j1
  · exact n4360_0_0j2
  · exact n4360_0_0j3
  · exact n4360_0_0j4
  · exact n4360_0_0j5
  · exact n4360_0_0j6
  · exact n4360_0_0j7
  · exact n4360_0_0j8
  · exact n4360_0_0j9
  · exact n4360_0_0j10
private theorem n4361_0_0j0 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t0
private theorem n4361_0_0j1 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t1
private theorem n4361_0_0j2 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t2
private theorem n4361_0_0j3 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t3
private theorem n4361_0_0j5 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t5
private theorem n4361_0_0j6 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4361_0_0v (fun _ => activeSpan127) n4361_0_0t6
private theorem n4361_0_0j7 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t7
private theorem n4361_0_0j8 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t8
private theorem n4361_0_0j9 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4361_0_0v (by simp) n4361_0_0t9
private theorem n4361_0_0j4 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4361_valid endpointValue4362_valid endpointPass4361_4
private theorem n4361_0_0j10 : SpanFeatureComponent (atomOwner ⟨4361,by decide⟩) 127 (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) (⟨2082777,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4361_valid endpointValue4362_valid endpointPass4361_10
theorem atomReplay4361 : Numerics.SpanFeatureBounds (atomOwner ⟨4361,by decide⟩) (atomSpan ⟨4361,by decide⟩) (atomLeft ⟨4361,by decide⟩) (atomRight ⟨4361,by decide⟩) := by
  have hs : atomSpan ⟨4361,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4361,by decide⟩ = (⟨28792007497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4361,by decide⟩ = (⟨2082777,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4361_0_0j0
  · exact n4361_0_0j1
  · exact n4361_0_0j2
  · exact n4361_0_0j3
  · exact n4361_0_0j4
  · exact n4361_0_0j5
  · exact n4361_0_0j6
  · exact n4361_0_0j7
  · exact n4361_0_0j8
  · exact n4361_0_0j9
  · exact n4361_0_0j10
private theorem n4362_0_0j0 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t0
private theorem n4362_0_0j1 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t1
private theorem n4362_0_0j2 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t2
private theorem n4362_0_0j3 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t3
private theorem n4362_0_0j5 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t5
private theorem n4362_0_0j6 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4362_0_0v (fun _ => activeSpan127) n4362_0_0t6
private theorem n4362_0_0j7 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t7
private theorem n4362_0_0j8 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t8
private theorem n4362_0_0j9 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4362_0_0v (by simp) n4362_0_0t9
private theorem n4362_0_0j4 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4362_valid endpointValue4363_valid endpointPass4362_4
private theorem n4362_0_0j10 : SpanFeatureComponent (atomOwner ⟨4362,by decide⟩) 127 (⟨2082777,3276800,by decide,by decide⟩ : ℚ) (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4362_valid endpointValue4363_valid endpointPass4362_10
theorem atomReplay4362 : Numerics.SpanFeatureBounds (atomOwner ⟨4362,by decide⟩) (atomSpan ⟨4362,by decide⟩) (atomLeft ⟨4362,by decide⟩) (atomRight ⟨4362,by decide⟩) := by
  have hs : atomSpan ⟨4362,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4362,by decide⟩ = (⟨2082777,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4362,by decide⟩ = (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4362_0_0j0
  · exact n4362_0_0j1
  · exact n4362_0_0j2
  · exact n4362_0_0j3
  · exact n4362_0_0j4
  · exact n4362_0_0j5
  · exact n4362_0_0j6
  · exact n4362_0_0j7
  · exact n4362_0_0j8
  · exact n4362_0_0j9
  · exact n4362_0_0j10
private theorem n4363_0_0j0 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t0
private theorem n4363_0_0j1 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t1
private theorem n4363_0_0j2 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t2
private theorem n4363_0_0j3 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t3
private theorem n4363_0_0j5 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t5
private theorem n4363_0_0j6 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4363_0_0v (fun _ => activeSpan127) n4363_0_0t6
private theorem n4363_0_0j7 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t7
private theorem n4363_0_0j8 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t8
private theorem n4363_0_0j9 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4363_0_0v (by simp) n4363_0_0t9
private theorem n4363_0_0j4 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4363_valid endpointValue4364_valid endpointPass4363_4
private theorem n4363_0_0j10 : SpanFeatureComponent (atomOwner ⟨4363,by decide⟩) 127 (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4363_valid endpointValue4364_valid endpointPass4363_10
theorem atomReplay4363 : Numerics.SpanFeatureBounds (atomOwner ⟨4363,by decide⟩) (atomSpan ⟨4363,by decide⟩) (atomLeft ⟨4363,by decide⟩) (atomRight ⟨4363,by decide⟩) := by
  have hs : atomSpan ⟨4363,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4363,by decide⟩ = (⟨5758522459,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4363,by decide⟩ = (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4363_0_0j0
  · exact n4363_0_0j1
  · exact n4363_0_0j2
  · exact n4363_0_0j3
  · exact n4363_0_0j4
  · exact n4363_0_0j5
  · exact n4363_0_0j6
  · exact n4363_0_0j7
  · exact n4363_0_0j8
  · exact n4363_0_0j9
  · exact n4363_0_0j10
private theorem n4364_0_0j0 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t0
private theorem n4364_0_0j1 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t1
private theorem n4364_0_0j2 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t2
private theorem n4364_0_0j3 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t3
private theorem n4364_0_0j5 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t5
private theorem n4364_0_0j6 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4364_0_0v (fun _ => activeSpan127) n4364_0_0t6
private theorem n4364_0_0j7 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t7
private theorem n4364_0_0j8 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t8
private theorem n4364_0_0j9 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4364_0_0v (by simp) n4364_0_0t9
private theorem n4364_0_0j4 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4364_valid endpointValue4365_valid endpointPass4364_4
private theorem n4364_0_0j10 : SpanFeatureComponent (atomOwner ⟨4364,by decide⟩) 127 (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4364_valid endpointValue4365_valid endpointPass4364_10
theorem atomReplay4364 : Numerics.SpanFeatureBounds (atomOwner ⟨4364,by decide⟩) (atomSpan ⟨4364,by decide⟩) (atomLeft ⟨4364,by decide⟩) (atomRight ⟨4364,by decide⟩) := by
  have hs : atomSpan ⟨4364,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4364,by decide⟩ = (⟨3599114579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4364,by decide⟩ = (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4364_0_0j0
  · exact n4364_0_0j1
  · exact n4364_0_0j2
  · exact n4364_0_0j3
  · exact n4364_0_0j4
  · exact n4364_0_0j5
  · exact n4364_0_0j6
  · exact n4364_0_0j7
  · exact n4364_0_0j8
  · exact n4364_0_0j9
  · exact n4364_0_0j10
private theorem n4365_0_0j0 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t0
private theorem n4365_0_0j1 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t1
private theorem n4365_0_0j2 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t2
private theorem n4365_0_0j3 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t3
private theorem n4365_0_0j5 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t5
private theorem n4365_0_0j6 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4365_0_0v (fun _ => activeSpan127) n4365_0_0t6
private theorem n4365_0_0j7 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t7
private theorem n4365_0_0j8 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t8
private theorem n4365_0_0j9 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4365_0_0v (by simp) n4365_0_0t9
private theorem n4365_0_0j4 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4365_valid endpointValue4366_valid endpointPass4365_4
private theorem n4365_0_0j10 : SpanFeatureComponent (atomOwner ⟨4365,by decide⟩) 127 (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) (⟨449898893,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4365_valid endpointValue4366_valid endpointPass4365_10
theorem atomReplay4365 : Numerics.SpanFeatureBounds (atomOwner ⟨4365,by decide⟩) (atomSpan ⟨4365,by decide⟩) (atomLeft ⟨4365,by decide⟩) (atomRight ⟨4365,by decide⟩) := by
  have hs : atomSpan ⟨4365,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4365,by decide⟩ = (⟨1066415639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4365,by decide⟩ = (⟨449898893,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4365_0_0j0
  · exact n4365_0_0j1
  · exact n4365_0_0j2
  · exact n4365_0_0j3
  · exact n4365_0_0j4
  · exact n4365_0_0j5
  · exact n4365_0_0j6
  · exact n4365_0_0j7
  · exact n4365_0_0j8
  · exact n4365_0_0j9
  · exact n4365_0_0j10
private theorem n4366_0_0j0 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t0
private theorem n4366_0_0j1 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t1
private theorem n4366_0_0j2 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t2
private theorem n4366_0_0j3 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t3
private theorem n4366_0_0j5 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t5
private theorem n4366_0_0j6 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4366_0_0v (fun _ => activeSpan127) n4366_0_0t6
private theorem n4366_0_0j7 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t7
private theorem n4366_0_0j8 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t8
private theorem n4366_0_0j9 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4366_0_0v (by simp) n4366_0_0t9
private theorem n4366_0_0j4 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4366_valid endpointValue4367_valid endpointPass4366_4
private theorem n4366_0_0j10 : SpanFeatureComponent (atomOwner ⟨4366,by decide⟩) 127 (⟨449898893,707788800,by decide,by decide⟩ : ℚ) (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4366_valid endpointValue4367_valid endpointPass4366_10
theorem atomReplay4366 : Numerics.SpanFeatureBounds (atomOwner ⟨4366,by decide⟩) (atomSpan ⟨4366,by decide⟩) (atomLeft ⟨4366,by decide⟩) (atomRight ⟨4366,by decide⟩) := by
  have hs : atomSpan ⟨4366,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4366,by decide⟩ = (⟨449898893,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4366,by decide⟩ = (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4366_0_0j0
  · exact n4366_0_0j1
  · exact n4366_0_0j2
  · exact n4366_0_0j3
  · exact n4366_0_0j4
  · exact n4366_0_0j5
  · exact n4366_0_0j6
  · exact n4366_0_0j7
  · exact n4366_0_0j8
  · exact n4366_0_0j9
  · exact n4366_0_0j10
private theorem n4367_0_0j0 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t0
private theorem n4367_0_0j1 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t1
private theorem n4367_0_0j2 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t2
private theorem n4367_0_0j3 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t3
private theorem n4367_0_0j5 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t5
private theorem n4367_0_0j6 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4367_0_0v (fun _ => activeSpan127) n4367_0_0t6
private theorem n4367_0_0j7 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t7
private theorem n4367_0_0j8 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t8
private theorem n4367_0_0j9 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4367_0_0v (by simp) n4367_0_0t9
private theorem n4367_0_0j4 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4367_valid endpointValue4368_valid endpointPass4367_4
private theorem n4367_0_0j10 : SpanFeatureComponent (atomOwner ⟨4367,by decide⟩) 127 (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) (⟨26661247,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4367_valid endpointValue4368_valid endpointPass4367_10
theorem atomReplay4367 : Numerics.SpanFeatureBounds (atomOwner ⟨4367,by decide⟩) (atomSpan ⟨4367,by decide⟩) (atomLeft ⟨4367,by decide⟩) (atomRight ⟨4367,by decide⟩) := by
  have hs : atomSpan ⟨4367,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4367,by decide⟩ = (⟨28793837323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4367,by decide⟩ = (⟨26661247,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4367_0_0j0
  · exact n4367_0_0j1
  · exact n4367_0_0j2
  · exact n4367_0_0j3
  · exact n4367_0_0j4
  · exact n4367_0_0j5
  · exact n4367_0_0j6
  · exact n4367_0_0j7
  · exact n4367_0_0j8
  · exact n4367_0_0j9
  · exact n4367_0_0j10
private theorem n4368_0_0j0 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t0
private theorem n4368_0_0j1 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t1
private theorem n4368_0_0j2 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t2
private theorem n4368_0_0j3 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t3
private theorem n4368_0_0j5 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t5
private theorem n4368_0_0j6 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4368_0_0v (fun _ => activeSpan127) n4368_0_0t6
private theorem n4368_0_0j7 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t7
private theorem n4368_0_0j8 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t8
private theorem n4368_0_0j9 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4368_0_0v (by simp) n4368_0_0t9
private theorem n4368_0_0j4 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4368_valid endpointValue4369_valid endpointPass4368_4
private theorem n4368_0_0j10 : SpanFeatureComponent (atomOwner ⟨4368,by decide⟩) 127 (⟨26661247,41943040,by decide,by decide⟩ : ℚ) (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4368_valid endpointValue4369_valid endpointPass4368_10
theorem atomReplay4368 : Numerics.SpanFeatureBounds (atomOwner ⟨4368,by decide⟩) (atomSpan ⟨4368,by decide⟩) (atomLeft ⟨4368,by decide⟩) (atomRight ⟨4368,by decide⟩) := by
  have hs : atomSpan ⟨4368,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4368,by decide⟩ = (⟨26661247,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4368,by decide⟩ = (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4368_0_0j0
  · exact n4368_0_0j1
  · exact n4368_0_0j2
  · exact n4368_0_0j3
  · exact n4368_0_0j4
  · exact n4368_0_0j5
  · exact n4368_0_0j6
  · exact n4368_0_0j7
  · exact n4368_0_0j8
  · exact n4368_0_0j9
  · exact n4368_0_0j10
private theorem n4369_0_0j0 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t0
private theorem n4369_0_0j1 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t1
private theorem n4369_0_0j2 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t2
private theorem n4369_0_0j3 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t3
private theorem n4369_0_0j5 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t5
private theorem n4369_0_0j6 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4369_0_0v (fun _ => activeSpan127) n4369_0_0t6
private theorem n4369_0_0j7 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t7
private theorem n4369_0_0j8 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t8
private theorem n4369_0_0j9 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4369_0_0v (by simp) n4369_0_0t9
private theorem n4369_0_0j4 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4369_valid endpointValue4370_valid endpointPass4369_4
private theorem n4369_0_0j10 : SpanFeatureComponent (atomOwner ⟨4369,by decide⟩) 127 (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) (⟨7029973,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4369_valid endpointValue4370_valid endpointPass4369_10
theorem atomReplay4369 : Numerics.SpanFeatureBounds (atomOwner ⟨4369,by decide⟩) (atomSpan ⟨4369,by decide⟩) (atomLeft ⟨4369,by decide⟩) (atomRight ⟨4369,by decide⟩) := by
  have hs : atomSpan ⟨4369,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4369,by decide⟩ = (⟨28794457457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4369,by decide⟩ = (⟨7029973,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4369_0_0j0
  · exact n4369_0_0j1
  · exact n4369_0_0j2
  · exact n4369_0_0j3
  · exact n4369_0_0j4
  · exact n4369_0_0j5
  · exact n4369_0_0j6
  · exact n4369_0_0j7
  · exact n4369_0_0j8
  · exact n4369_0_0j9
  · exact n4369_0_0j10
private theorem n4370_0_0j0 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t0
private theorem n4370_0_0j1 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t1
private theorem n4370_0_0j2 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t2
private theorem n4370_0_0j3 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t3
private theorem n4370_0_0j5 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t5
private theorem n4370_0_0j6 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4370_0_0v (fun _ => activeSpan127) n4370_0_0t6
private theorem n4370_0_0j7 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t7
private theorem n4370_0_0j8 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t8
private theorem n4370_0_0j9 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4370_0_0v (by simp) n4370_0_0t9
private theorem n4370_0_0j4 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4370_valid endpointValue4371_valid endpointPass4370_4
private theorem n4370_0_0j10 : SpanFeatureComponent (atomOwner ⟨4370,by decide⟩) 127 (⟨7029973,11059200,by decide,by decide⟩ : ℚ) (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4370_valid endpointValue4371_valid endpointPass4370_10
theorem atomReplay4370 : Numerics.SpanFeatureBounds (atomOwner ⟨4370,by decide⟩) (atomSpan ⟨4370,by decide⟩) (atomLeft ⟨4370,by decide⟩) (atomRight ⟨4370,by decide⟩) := by
  have hs : atomSpan ⟨4370,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4370,by decide⟩ = (⟨7029973,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4370,by decide⟩ = (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4370_0_0j0
  · exact n4370_0_0j1
  · exact n4370_0_0j2
  · exact n4370_0_0j3
  · exact n4370_0_0j4
  · exact n4370_0_0j5
  · exact n4370_0_0j6
  · exact n4370_0_0j7
  · exact n4370_0_0j8
  · exact n4370_0_0j9
  · exact n4370_0_0j10
private theorem n4371_0_0j0 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t0
private theorem n4371_0_0j1 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t1
private theorem n4371_0_0j2 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t2
private theorem n4371_0_0j3 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t3
private theorem n4371_0_0j5 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t5
private theorem n4371_0_0j6 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4371_0_0v (fun _ => activeSpan127) n4371_0_0t6
private theorem n4371_0_0j7 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t7
private theorem n4371_0_0j8 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t8
private theorem n4371_0_0j9 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4371_0_0v (by simp) n4371_0_0t9
private theorem n4371_0_0j4 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4371_valid endpointValue4372_valid endpointPass4371_4
private theorem n4371_0_0j10 : SpanFeatureComponent (atomOwner ⟨4371,by decide⟩) 127 (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4371_valid endpointValue4372_valid endpointPass4371_10
theorem atomReplay4371 : Numerics.SpanFeatureBounds (atomOwner ⟨4371,by decide⟩) (atomSpan ⟨4371,by decide⟩) (atomLeft ⟨4371,by decide⟩) (atomRight ⟨4371,by decide⟩) := by
  have hs : atomSpan ⟨4371,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4371,by decide⟩ = (⟨1066484541,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4371,by decide⟩ = (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4371_0_0j0
  · exact n4371_0_0j1
  · exact n4371_0_0j2
  · exact n4371_0_0j3
  · exact n4371_0_0j4
  · exact n4371_0_0j5
  · exact n4371_0_0j6
  · exact n4371_0_0j7
  · exact n4371_0_0j8
  · exact n4371_0_0j9
  · exact n4371_0_0j10
private theorem n4372_0_0j0 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t0
private theorem n4372_0_0j1 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t1
private theorem n4372_0_0j2 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t2
private theorem n4372_0_0j3 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t3
private theorem n4372_0_0j5 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t5
private theorem n4372_0_0j6 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4372_0_0v (fun _ => activeSpan127) n4372_0_0t6
private theorem n4372_0_0j7 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t7
private theorem n4372_0_0j8 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t8
private theorem n4372_0_0j9 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4372_0_0v (by simp) n4372_0_0t9
private theorem n4372_0_0j4 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4372_valid endpointValue4373_valid endpointPass4372_4
private theorem n4372_0_0j10 : SpanFeatureComponent (atomOwner ⟨4372,by decide⟩) 127 (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4372_valid endpointValue4373_valid endpointPass4372_10
theorem atomReplay4372 : Numerics.SpanFeatureBounds (atomOwner ⟨4372,by decide⟩) (atomSpan ⟨4372,by decide⟩) (atomLeft ⟨4372,by decide⟩) (atomRight ⟨4372,by decide⟩) := by
  have hs : atomSpan ⟨4372,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4372,by decide⟩ = (⟨3599424631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4372,by decide⟩ = (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4372_0_0j0
  · exact n4372_0_0j1
  · exact n4372_0_0j2
  · exact n4372_0_0j3
  · exact n4372_0_0j4
  · exact n4372_0_0j5
  · exact n4372_0_0j6
  · exact n4372_0_0j7
  · exact n4372_0_0j8
  · exact n4372_0_0j9
  · exact n4372_0_0j10
private theorem n4373_0_0j0 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t0
private theorem n4373_0_0j1 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t1
private theorem n4373_0_0j2 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t2
private theorem n4373_0_0j3 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t3
private theorem n4373_0_0j5 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t5
private theorem n4373_0_0j6 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4373_0_0v (fun _ => activeSpan127) n4373_0_0t6
private theorem n4373_0_0j7 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t7
private theorem n4373_0_0j8 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t8
private theorem n4373_0_0j9 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4373_0_0v (by simp) n4373_0_0t9
private theorem n4373_0_0j4 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4373_valid endpointValue4374_valid endpointPass4373_4
private theorem n4373_0_0j10 : SpanFeatureComponent (atomOwner ⟨4373,by decide⟩) 127 (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) (⟨16664369,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4373_valid endpointValue4374_valid endpointPass4373_10
theorem atomReplay4373 : Numerics.SpanFeatureBounds (atomOwner ⟨4373,by decide⟩) (atomSpan ⟨4373,by decide⟩) (atomLeft ⟨4373,by decide⟩) (atomRight ⟨4373,by decide⟩) := by
  have hs : atomSpan ⟨4373,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4373,by decide⟩ = (⟨1151828509,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4373,by decide⟩ = (⟨16664369,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4373_0_0j0
  · exact n4373_0_0j1
  · exact n4373_0_0j2
  · exact n4373_0_0j3
  · exact n4373_0_0j4
  · exact n4373_0_0j5
  · exact n4373_0_0j6
  · exact n4373_0_0j7
  · exact n4373_0_0j8
  · exact n4373_0_0j9
  · exact n4373_0_0j10
private theorem n4374_0_0j0 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t0
private theorem n4374_0_0j1 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t1
private theorem n4374_0_0j2 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t2
private theorem n4374_0_0j3 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t3
private theorem n4374_0_0j5 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t5
private theorem n4374_0_0j6 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4374_0_0v (fun _ => activeSpan127) n4374_0_0t6
private theorem n4374_0_0j7 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t7
private theorem n4374_0_0j8 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t8
private theorem n4374_0_0j9 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4374_0_0v (by simp) n4374_0_0t9
private theorem n4374_0_0j4 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4374_valid endpointValue4375_valid endpointPass4374_4
private theorem n4374_0_0j10 : SpanFeatureComponent (atomOwner ⟨4374,by decide⟩) 127 (⟨16664369,26214400,by decide,by decide⟩ : ℚ) (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4374_valid endpointValue4375_valid endpointPass4374_10
theorem atomReplay4374 : Numerics.SpanFeatureBounds (atomOwner ⟨4374,by decide⟩) (atomSpan ⟨4374,by decide⟩) (atomLeft ⟨4374,by decide⟩) (atomRight ⟨4374,by decide⟩) := by
  have hs : atomSpan ⟨4374,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4374,by decide⟩ = (⟨16664369,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4374,by decide⟩ = (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4374_0_0j0
  · exact n4374_0_0j1
  · exact n4374_0_0j2
  · exact n4374_0_0j3
  · exact n4374_0_0j4
  · exact n4374_0_0j5
  · exact n4374_0_0j6
  · exact n4374_0_0j7
  · exact n4374_0_0j8
  · exact n4374_0_0j9
  · exact n4374_0_0j10
private theorem n4375_0_0j0 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t0
private theorem n4375_0_0j1 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t1
private theorem n4375_0_0j2 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t2
private theorem n4375_0_0j3 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t3
private theorem n4375_0_0j5 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t5
private theorem n4375_0_0j6 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4375_0_0v (fun _ => activeSpan127) n4375_0_0t6
private theorem n4375_0_0j7 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t7
private theorem n4375_0_0j8 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t8
private theorem n4375_0_0j9 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4375_0_0v (by simp) n4375_0_0t9
private theorem n4375_0_0j4 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4375_valid endpointValue4376_valid endpointPass4375_4
private theorem n4375_0_0j10 : SpanFeatureComponent (atomOwner ⟨4375,by decide⟩) 127 (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4375_valid endpointValue4376_valid endpointPass4375_10
theorem atomReplay4375 : Numerics.SpanFeatureBounds (atomOwner ⟨4375,by decide⟩) (atomSpan ⟨4375,by decide⟩) (atomLeft ⟨4375,by decide⟩) (atomRight ⟨4375,by decide⟩) := by
  have hs : atomSpan ⟨4375,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4375,by decide⟩ = (⟨28796347763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4375,by decide⟩ = (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4375_0_0j0
  · exact n4375_0_0j1
  · exact n4375_0_0j2
  · exact n4375_0_0j3
  · exact n4375_0_0j4
  · exact n4375_0_0j5
  · exact n4375_0_0j6
  · exact n4375_0_0j7
  · exact n4375_0_0j8
  · exact n4375_0_0j9
  · exact n4375_0_0j10
private theorem n4376_0_0j0 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t0
private theorem n4376_0_0j1 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t1
private theorem n4376_0_0j2 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t2
private theorem n4376_0_0j3 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t3
private theorem n4376_0_0j5 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t5
private theorem n4376_0_0j6 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4376_0_0v (fun _ => activeSpan127) n4376_0_0t6
private theorem n4376_0_0j7 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t7
private theorem n4376_0_0j8 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t8
private theorem n4376_0_0j9 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4376_0_0v (by simp) n4376_0_0t9
private theorem n4376_0_0j4 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4376_valid endpointValue4377_valid endpointPass4376_4
private theorem n4376_0_0j10 : SpanFeatureComponent (atomOwner ⟨4376,by decide⟩) 127 (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4376_valid endpointValue4377_valid endpointPass4376_10
theorem atomReplay4376 : Numerics.SpanFeatureBounds (atomOwner ⟨4376,by decide⟩) (atomSpan ⟨4376,by decide⟩) (atomLeft ⟨4376,by decide⟩) (atomRight ⟨4376,by decide⟩) := by
  have hs : atomSpan ⟨4376,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4376,by decide⟩ = (⟨3599583389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4376,by decide⟩ = (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4376_0_0j0
  · exact n4376_0_0j1
  · exact n4376_0_0j2
  · exact n4376_0_0j3
  · exact n4376_0_0j4
  · exact n4376_0_0j5
  · exact n4376_0_0j6
  · exact n4376_0_0j7
  · exact n4376_0_0j8
  · exact n4376_0_0j9
  · exact n4376_0_0j10
private theorem n4377_0_0j0 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t0
private theorem n4377_0_0j1 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t1
private theorem n4377_0_0j2 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t2
private theorem n4377_0_0j3 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t3
private theorem n4377_0_0j5 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t5
private theorem n4377_0_0j6 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4377_0_0v (fun _ => activeSpan127) n4377_0_0t6
private theorem n4377_0_0j7 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t7
private theorem n4377_0_0j8 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t8
private theorem n4377_0_0j9 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4377_0_0v (by simp) n4377_0_0t9
private theorem n4377_0_0j4 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4377_valid endpointValue4378_valid endpointPass4377_4
private theorem n4377_0_0j10 : SpanFeatureComponent (atomOwner ⟨4377,by decide⟩) 127 (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) (⟨11248949,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4377_valid endpointValue4378_valid endpointPass4377_10
theorem atomReplay4377 : Numerics.SpanFeatureBounds (atomOwner ⟨4377,by decide⟩) (atomSpan ⟨4377,by decide⟩) (atomLeft ⟨4377,by decide⟩) (atomRight ⟨4377,by decide⟩) := by
  have hs : atomSpan ⟨4377,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4377,by decide⟩ = (⟨1066555099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4377,by decide⟩ = (⟨11248949,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4377_0_0j0
  · exact n4377_0_0j1
  · exact n4377_0_0j2
  · exact n4377_0_0j3
  · exact n4377_0_0j4
  · exact n4377_0_0j5
  · exact n4377_0_0j6
  · exact n4377_0_0j7
  · exact n4377_0_0j8
  · exact n4377_0_0j9
  · exact n4377_0_0j10
private theorem n4378_0_0j0 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t0
private theorem n4378_0_0j1 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t1
private theorem n4378_0_0j2 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t2
private theorem n4378_0_0j3 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t3
private theorem n4378_0_0j5 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t5
private theorem n4378_0_0j6 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4378_0_0v (fun _ => activeSpan127) n4378_0_0t6
private theorem n4378_0_0j7 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t7
private theorem n4378_0_0j8 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t8
private theorem n4378_0_0j9 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4378_0_0v (by simp) n4378_0_0t9
private theorem n4378_0_0j4 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4378_valid endpointValue4379_valid endpointPass4378_4
private theorem n4378_0_0j10 : SpanFeatureComponent (atomOwner ⟨4378,by decide⟩) 127 (⟨11248949,17694720,by decide,by decide⟩ : ℚ) (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4378_valid endpointValue4379_valid endpointPass4378_10
theorem atomReplay4378 : Numerics.SpanFeatureBounds (atomOwner ⟨4378,by decide⟩) (atomSpan ⟨4378,by decide⟩) (atomLeft ⟨4378,by decide⟩) (atomRight ⟨4378,by decide⟩) := by
  have hs : atomSpan ⟨4378,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4378,by decide⟩ = (⟨11248949,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4378,by decide⟩ = (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4378_0_0j0
  · exact n4378_0_0j1
  · exact n4378_0_0j2
  · exact n4378_0_0j3
  · exact n4378_0_0j4
  · exact n4378_0_0j5
  · exact n4378_0_0j6
  · exact n4378_0_0j7
  · exact n4378_0_0j8
  · exact n4378_0_0j9
  · exact n4378_0_0j10
private theorem n4379_0_0j0 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t0
private theorem n4379_0_0j1 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t1
private theorem n4379_0_0j2 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t2
private theorem n4379_0_0j3 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t3
private theorem n4379_0_0j5 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t5
private theorem n4379_0_0j6 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4379_0_0v (fun _ => activeSpan127) n4379_0_0t6
private theorem n4379_0_0j7 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t7
private theorem n4379_0_0j8 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t8
private theorem n4379_0_0j9 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4379_0_0v (by simp) n4379_0_0t9
private theorem n4379_0_0j4 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4379_valid endpointValue4380_valid endpointPass4379_4
private theorem n4379_0_0j10 : SpanFeatureComponent (atomOwner ⟨4379,by decide⟩) 127 (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) (⟨133323873,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4379_valid endpointValue4380_valid endpointPass4379_10
theorem atomReplay4379 : Numerics.SpanFeatureBounds (atomOwner ⟨4379,by decide⟩) (atomSpan ⟨4379,by decide⟩) (atomLeft ⟨4379,by decide⟩) (atomRight ⟨4379,by decide⟩) := by
  have hs : atomSpan ⟨4379,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4379,by decide⟩ = (⟨28797632407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4379,by decide⟩ = (⟨133323873,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4379_0_0j0
  · exact n4379_0_0j1
  · exact n4379_0_0j2
  · exact n4379_0_0j3
  · exact n4379_0_0j4
  · exact n4379_0_0j5
  · exact n4379_0_0j6
  · exact n4379_0_0j7
  · exact n4379_0_0j8
  · exact n4379_0_0j9
  · exact n4379_0_0j10
private theorem n4380_0_0j0 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t0
private theorem n4380_0_0j1 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t1
private theorem n4380_0_0j2 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t2
private theorem n4380_0_0j3 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t3
private theorem n4380_0_0j5 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t5
private theorem n4380_0_0j6 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4380_0_0v (fun _ => activeSpan127) n4380_0_0t6
private theorem n4380_0_0j7 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t7
private theorem n4380_0_0j8 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t8
private theorem n4380_0_0j9 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4380_0_0v (by simp) n4380_0_0t9
private theorem n4380_0_0j4 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4380_valid endpointValue4381_valid endpointPass4380_4
private theorem n4380_0_0j10 : SpanFeatureComponent (atomOwner ⟨4380,by decide⟩) 127 (⟨133323873,209715200,by decide,by decide⟩ : ℚ) (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4380_valid endpointValue4381_valid endpointPass4380_10
theorem atomReplay4380 : Numerics.SpanFeatureBounds (atomOwner ⟨4380,by decide⟩) (atomSpan ⟨4380,by decide⟩) (atomLeft ⟨4380,by decide⟩) (atomRight ⟨4380,by decide⟩) := by
  have hs : atomSpan ⟨4380,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4380,by decide⟩ = (⟨133323873,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4380,by decide⟩ = (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4380_0_0j0
  · exact n4380_0_0j1
  · exact n4380_0_0j2
  · exact n4380_0_0j3
  · exact n4380_0_0j4
  · exact n4380_0_0j5
  · exact n4380_0_0j6
  · exact n4380_0_0j7
  · exact n4380_0_0j8
  · exact n4380_0_0j9
  · exact n4380_0_0j10
private theorem n4381_0_0j0 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t0
private theorem n4381_0_0j1 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t1
private theorem n4381_0_0j2 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t2
private theorem n4381_0_0j3 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t3
private theorem n4381_0_0j5 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t5
private theorem n4381_0_0j6 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4381_0_0v (fun _ => activeSpan127) n4381_0_0t6
private theorem n4381_0_0j7 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t7
private theorem n4381_0_0j8 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t8
private theorem n4381_0_0j9 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4381_0_0v (by simp) n4381_0_0t9
private theorem n4381_0_0j4 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4381_valid endpointValue4382_valid endpointPass4381_4
private theorem n4381_0_0j10 : SpanFeatureComponent (atomOwner ⟨4381,by decide⟩) 127 (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) (⟨449978257,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4381_valid endpointValue4382_valid endpointPass4381_10
theorem atomReplay4381 : Numerics.SpanFeatureBounds (atomOwner ⟨4381,by decide⟩) (atomSpan ⟨4381,by decide⟩) (atomLeft ⟨4381,by decide⟩) (atomRight ⟨4381,by decide⟩) := by
  have hs : atomSpan ⟨4381,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4381,by decide⟩ = (⟨28798281917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4381,by decide⟩ = (⟨449978257,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4381_0_0j0
  · exact n4381_0_0j1
  · exact n4381_0_0j2
  · exact n4381_0_0j3
  · exact n4381_0_0j4
  · exact n4381_0_0j5
  · exact n4381_0_0j6
  · exact n4381_0_0j7
  · exact n4381_0_0j8
  · exact n4381_0_0j9
  · exact n4381_0_0j10
private theorem n4382_0_0j0 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t0
private theorem n4382_0_0j1 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t1
private theorem n4382_0_0j2 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t2
private theorem n4382_0_0j3 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t3
private theorem n4382_0_0j5 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t5
private theorem n4382_0_0j6 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4382_0_0v (fun _ => activeSpan127) n4382_0_0t6
private theorem n4382_0_0j7 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t7
private theorem n4382_0_0j8 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t8
private theorem n4382_0_0j9 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4382_0_0v (by simp) n4382_0_0t9
private theorem n4382_0_0j4 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4382_valid endpointValue4383_valid endpointPass4382_4
private theorem n4382_0_0j10 : SpanFeatureComponent (atomOwner ⟨4382,by decide⟩) 127 (⟨449978257,707788800,by decide,by decide⟩ : ℚ) (⟨213325453,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4382_valid endpointValue4383_valid endpointPass4382_10
theorem atomReplay4382 : Numerics.SpanFeatureBounds (atomOwner ⟨4382,by decide⟩) (atomSpan ⟨4382,by decide⟩) (atomLeft ⟨4382,by decide⟩) (atomRight ⟨4382,by decide⟩) := by
  have hs : atomSpan ⟨4382,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4382,by decide⟩ = (⟨449978257,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4382,by decide⟩ = (⟨213325453,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4382_0_0j0
  · exact n4382_0_0j1
  · exact n4382_0_0j2
  · exact n4382_0_0j3
  · exact n4382_0_0j4
  · exact n4382_0_0j5
  · exact n4382_0_0j6
  · exact n4382_0_0j7
  · exact n4382_0_0j8
  · exact n4382_0_0j9
  · exact n4382_0_0j10
private theorem n4383_0_0j0 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t0
private theorem n4383_0_0j1 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t1
private theorem n4383_0_0j2 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t2
private theorem n4383_0_0j3 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t3
private theorem n4383_0_0j5 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t5
private theorem n4383_0_0j6 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4383_0_0v (fun _ => activeSpan127) n4383_0_0t6
private theorem n4383_0_0j7 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t7
private theorem n4383_0_0j8 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t8
private theorem n4383_0_0j9 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4383_0_0v (by simp) n4383_0_0t9
private theorem n4383_0_0j4 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4383_valid endpointValue4384_valid endpointPass4383_4
private theorem n4383_0_0j10 : SpanFeatureComponent (atomOwner ⟨4383,by decide⟩) 127 (⟨213325453,335544320,by decide,by decide⟩ : ℚ) (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4383_valid endpointValue4384_valid endpointPass4383_10
theorem atomReplay4383 : Numerics.SpanFeatureBounds (atomOwner ⟨4383,by decide⟩) (atomSpan ⟨4383,by decide⟩) (atomLeft ⟨4383,by decide⟩) (atomRight ⟨4383,by decide⟩) := by
  have hs : atomSpan ⟨4383,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4383,by decide⟩ = (⟨213325453,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4383,by decide⟩ = (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4383_0_0j0
  · exact n4383_0_0j1
  · exact n4383_0_0j2
  · exact n4383_0_0j3
  · exact n4383_0_0j4
  · exact n4383_0_0j5
  · exact n4383_0_0j6
  · exact n4383_0_0j7
  · exact n4383_0_0j8
  · exact n4383_0_0j9
  · exact n4383_0_0j10

theorem replayPart136 : CoversIndices AtomReplayed 4352 4384 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4352 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4352
  · intro h
    exact atomReplay4353
  · intro h
    exact atomReplay4354
  · intro h
    exact atomReplay4355
  · intro h
    exact atomReplay4356
  · intro h
    exact atomReplay4357
  · intro h
    exact atomReplay4358
  · intro h
    exact atomReplay4359
  · intro h
    exact atomReplay4360
  · intro h
    exact atomReplay4361
  · intro h
    exact atomReplay4362
  · intro h
    exact atomReplay4363
  · intro h
    exact atomReplay4364
  · intro h
    exact atomReplay4365
  · intro h
    exact atomReplay4366
  · intro h
    exact atomReplay4367
  · intro h
    exact atomReplay4368
  · intro h
    exact atomReplay4369
  · intro h
    exact atomReplay4370
  · intro h
    exact atomReplay4371
  · intro h
    exact atomReplay4372
  · intro h
    exact atomReplay4373
  · intro h
    exact atomReplay4374
  · intro h
    exact atomReplay4375
  · intro h
    exact atomReplay4376
  · intro h
    exact atomReplay4377
  · intro h
    exact atomReplay4378
  · intro h
    exact atomReplay4379
  · intro h
    exact atomReplay4380
  · intro h
    exact atomReplay4381
  · intro h
    exact atomReplay4382
  · intro h
    exact atomReplay4383
end Frankl.CertificateFeature
