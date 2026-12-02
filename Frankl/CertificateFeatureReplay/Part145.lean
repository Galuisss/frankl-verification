import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part145
import Frankl.CertificateFeatureReplay.Part143
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4640_0_0j0 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t0
private theorem n4640_0_0j1 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t1
private theorem n4640_0_0j2 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t2
private theorem n4640_0_0j3 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t3
private theorem n4640_0_0j5 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t5
private theorem n4640_0_0j6 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4640_0_0v (fun _ => activeSpan127) n4640_0_0t6
private theorem n4640_0_0j7 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t7
private theorem n4640_0_0j8 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t8
private theorem n4640_0_0j9 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4640_0_0v (by simp) n4640_0_0t9
private theorem n4640_0_0j4 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4640_valid endpointValue4641_valid endpointPass4640_4
private theorem n4640_0_0j10 : SpanFeatureComponent (atomOwner ⟨4640,by decide⟩) 127 (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4640_valid endpointValue4641_valid endpointPass4640_10
theorem atomReplay4640 : Numerics.SpanFeatureBounds (atomOwner ⟨4640,by decide⟩) (atomSpan ⟨4640,by decide⟩) (atomLeft ⟨4640,by decide⟩) (atomRight ⟨4640,by decide⟩) := by
  have hs : atomSpan ⟨4640,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4640,by decide⟩ = (⟨3613121441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4640,by decide⟩ = (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4640_0_0j0
  · exact n4640_0_0j1
  · exact n4640_0_0j2
  · exact n4640_0_0j3
  · exact n4640_0_0j4
  · exact n4640_0_0j5
  · exact n4640_0_0j6
  · exact n4640_0_0j7
  · exact n4640_0_0j8
  · exact n4640_0_0j9
  · exact n4640_0_0j10
private theorem n4641_0_0j0 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t0
private theorem n4641_0_0j1 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t1
private theorem n4641_0_0j2 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t2
private theorem n4641_0_0j3 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t3
private theorem n4641_0_0j5 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t5
private theorem n4641_0_0j6 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4641_0_0v (fun _ => activeSpan127) n4641_0_0t6
private theorem n4641_0_0j7 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t7
private theorem n4641_0_0j8 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t8
private theorem n4641_0_0j9 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4641_0_0v (by simp) n4641_0_0t9
private theorem n4641_0_0j4 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4641_valid endpointValue4642_valid endpointPass4641_4
private theorem n4641_0_0j10 : SpanFeatureComponent (atomOwner ⟨4641,by decide⟩) 127 (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) (⟨110267,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4641_valid endpointValue4642_valid endpointPass4641_10
theorem atomReplay4641 : Numerics.SpanFeatureBounds (atomOwner ⟨4641,by decide⟩) (atomSpan ⟨4641,by decide⟩) (atomLeft ⟨4641,by decide⟩) (atomRight ⟨4641,by decide⟩) := by
  have hs : atomSpan ⟨4641,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4641,by decide⟩ = (⟨1070570451,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4641,by decide⟩ = (⟨110267,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4641_0_0j0
  · exact n4641_0_0j1
  · exact n4641_0_0j2
  · exact n4641_0_0j3
  · exact n4641_0_0j4
  · exact n4641_0_0j5
  · exact n4641_0_0j6
  · exact n4641_0_0j7
  · exact n4641_0_0j8
  · exact n4641_0_0j9
  · exact n4641_0_0j10
private theorem n4642_0_0j0 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t0
private theorem n4642_0_0j1 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t1
private theorem n4642_0_0j2 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t2
private theorem n4642_0_0j3 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t3
private theorem n4642_0_0j5 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t5
private theorem n4642_0_0j6 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4642_0_0v (fun _ => activeSpan127) n4642_0_0t6
private theorem n4642_0_0j7 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t7
private theorem n4642_0_0j8 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t8
private theorem n4642_0_0j9 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4642_0_0v (by simp) n4642_0_0t9
private theorem n4642_0_0j4 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4642_valid endpointValue4643_valid endpointPass4642_4
private theorem n4642_0_0j10 : SpanFeatureComponent (atomOwner ⟨4642,by decide⟩) 127 (⟨110267,172800,by decide,by decide⟩ : ℚ) (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4642_valid endpointValue4643_valid endpointPass4642_10
theorem atomReplay4642 : Numerics.SpanFeatureBounds (atomOwner ⟨4642,by decide⟩) (atomSpan ⟨4642,by decide⟩) (atomLeft ⟨4642,by decide⟩) (atomRight ⟨4642,by decide⟩) := by
  have hs : atomSpan ⟨4642,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4642,by decide⟩ = (⟨110267,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4642,by decide⟩ = (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4642_0_0j0
  · exact n4642_0_0j1
  · exact n4642_0_0j2
  · exact n4642_0_0j3
  · exact n4642_0_0j4
  · exact n4642_0_0j5
  · exact n4642_0_0j6
  · exact n4642_0_0j7
  · exact n4642_0_0j8
  · exact n4642_0_0j9
  · exact n4642_0_0j10
private theorem n4643_0_0j0 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t0
private theorem n4643_0_0j1 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t1
private theorem n4643_0_0j2 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t2
private theorem n4643_0_0j3 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t3
private theorem n4643_0_0j5 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t5
private theorem n4643_0_0j6 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4643_0_0v (fun _ => activeSpan127) n4643_0_0t6
private theorem n4643_0_0j7 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t7
private theorem n4643_0_0j8 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t8
private theorem n4643_0_0j9 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4643_0_0v (by simp) n4643_0_0t9
private theorem n4643_0_0j4 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4643_valid endpointValue4644_valid endpointPass4643_4
private theorem n4643_0_0j10 : SpanFeatureComponent (atomOwner ⟨4643,by decide⟩) 127 (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) (⟨133827277,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4643_valid endpointValue4644_valid endpointPass4643_10
theorem atomReplay4643 : Numerics.SpanFeatureBounds (atomOwner ⟨4643,by decide⟩) (atomSpan ⟨4643,by decide⟩) (atomLeft ⟨4643,by decide⟩) (atomRight ⟨4643,by decide⟩) := by
  have hs : atomSpan ⟨4643,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4643,by decide⟩ = (⟨5781252467,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4643,by decide⟩ = (⟨133827277,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4643_0_0j0
  · exact n4643_0_0j1
  · exact n4643_0_0j2
  · exact n4643_0_0j3
  · exact n4643_0_0j4
  · exact n4643_0_0j5
  · exact n4643_0_0j6
  · exact n4643_0_0j7
  · exact n4643_0_0j8
  · exact n4643_0_0j9
  · exact n4643_0_0j10
private theorem n4644_0_0j0 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t0
private theorem n4644_0_0j1 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t1
private theorem n4644_0_0j2 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t2
private theorem n4644_0_0j3 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t3
private theorem n4644_0_0j5 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t5
private theorem n4644_0_0j6 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4644_0_0v (fun _ => activeSpan127) n4644_0_0t6
private theorem n4644_0_0j7 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t7
private theorem n4644_0_0j8 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t8
private theorem n4644_0_0j9 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4644_0_0v (by simp) n4644_0_0t9
private theorem n4644_0_0j4 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4644_valid endpointValue4645_valid endpointPass4644_4
private theorem n4644_0_0j10 : SpanFeatureComponent (atomOwner ⟨4644,by decide⟩) 127 (⟨133827277,209715200,by decide,by decide⟩ : ℚ) (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4644_valid endpointValue4645_valid endpointPass4644_10
theorem atomReplay4644 : Numerics.SpanFeatureBounds (atomOwner ⟨4644,by decide⟩) (atomSpan ⟨4644,by decide⟩) (atomLeft ⟨4644,by decide⟩) (atomRight ⟨4644,by decide⟩) := by
  have hs : atomSpan ⟨4644,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4644,by decide⟩ = (⟨133827277,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4644,by decide⟩ = (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4644_0_0j0
  · exact n4644_0_0j1
  · exact n4644_0_0j2
  · exact n4644_0_0j3
  · exact n4644_0_0j4
  · exact n4644_0_0j5
  · exact n4644_0_0j6
  · exact n4644_0_0j7
  · exact n4644_0_0j8
  · exact n4644_0_0j9
  · exact n4644_0_0j10
private theorem n4645_0_0j0 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t0
private theorem n4645_0_0j1 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t1
private theorem n4645_0_0j2 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t2
private theorem n4645_0_0j3 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t3
private theorem n4645_0_0j5 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t5
private theorem n4645_0_0j6 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4645_0_0v (fun _ => activeSpan127) n4645_0_0t6
private theorem n4645_0_0j7 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t7
private theorem n4645_0_0j8 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t8
private theorem n4645_0_0j9 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4645_0_0v (by simp) n4645_0_0t9
private theorem n4645_0_0j4 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4645_valid endpointValue4646_valid endpointPass4645_4
private theorem n4645_0_0j10 : SpanFeatureComponent (atomOwner ⟨4645,by decide⟩) 127 (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) (⟨451680463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4645_valid endpointValue4646_valid endpointPass4645_10
theorem atomReplay4645 : Numerics.SpanFeatureBounds (atomOwner ⟨4645,by decide⟩) (atomSpan ⟨4645,by decide⟩) (atomLeft ⟨4645,by decide⟩) (atomRight ⟨4645,by decide⟩) := by
  have hs : atomSpan ⟨4645,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4645,by decide⟩ = (⟨28907120933,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4645,by decide⟩ = (⟨451680463,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4645_0_0j0
  · exact n4645_0_0j1
  · exact n4645_0_0j2
  · exact n4645_0_0j3
  · exact n4645_0_0j4
  · exact n4645_0_0j5
  · exact n4645_0_0j6
  · exact n4645_0_0j7
  · exact n4645_0_0j8
  · exact n4645_0_0j9
  · exact n4645_0_0j10
private theorem n4646_0_0j0 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t0
private theorem n4646_0_0j1 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t1
private theorem n4646_0_0j2 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t2
private theorem n4646_0_0j3 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t3
private theorem n4646_0_0j5 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t5
private theorem n4646_0_0j6 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4646_0_0v (fun _ => activeSpan127) n4646_0_0t6
private theorem n4646_0_0j7 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t7
private theorem n4646_0_0j8 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t8
private theorem n4646_0_0j9 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4646_0_0v (by simp) n4646_0_0t9
private theorem n4646_0_0j4 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4646_valid endpointValue4647_valid endpointPass4646_4
private theorem n4646_0_0j10 : SpanFeatureComponent (atomOwner ⟨4646,by decide⟩) 127 (⟨451680463,707788800,by decide,by decide⟩ : ℚ) (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4646_valid endpointValue4647_valid endpointPass4646_10
theorem atomReplay4646 : Numerics.SpanFeatureBounds (atomOwner ⟨4646,by decide⟩) (atomSpan ⟨4646,by decide⟩) (atomLeft ⟨4646,by decide⟩) (atomRight ⟨4646,by decide⟩) := by
  have hs : atomSpan ⟨4646,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4646,by decide⟩ = (⟨451680463,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4646,by decide⟩ = (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4646_0_0j0
  · exact n4646_0_0j1
  · exact n4646_0_0j2
  · exact n4646_0_0j3
  · exact n4646_0_0j4
  · exact n4646_0_0j5
  · exact n4646_0_0j6
  · exact n4646_0_0j7
  · exact n4646_0_0j8
  · exact n4646_0_0j9
  · exact n4646_0_0j10
private theorem n4647_0_0j0 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t0
private theorem n4647_0_0j1 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t1
private theorem n4647_0_0j2 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t2
private theorem n4647_0_0j3 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t3
private theorem n4647_0_0j5 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t5
private theorem n4647_0_0j6 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4647_0_0v (fun _ => activeSpan127) n4647_0_0t6
private theorem n4647_0_0j7 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t7
private theorem n4647_0_0j8 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t8
private theorem n4647_0_0j9 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4647_0_0v (by simp) n4647_0_0t9
private theorem n4647_0_0j4 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4647_valid endpointValue4648_valid endpointPass4647_4
private theorem n4647_0_0j10 : SpanFeatureComponent (atomOwner ⟨4647,by decide⟩) 127 (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) (⟨144542029,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4647_valid endpointValue4648_valid endpointPass4647_10
theorem atomReplay4647 : Numerics.SpanFeatureBounds (atomOwner ⟨4647,by decide⟩) (atomSpan ⟨4647,by decide⟩) (atomLeft ⟨4647,by decide⟩) (atomRight ⟨4647,by decide⟩) := by
  have hs : atomSpan ⟨4647,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4647,by decide⟩ = (⟨1070665849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4647,by decide⟩ = (⟨144542029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4647_0_0j0
  · exact n4647_0_0j1
  · exact n4647_0_0j2
  · exact n4647_0_0j3
  · exact n4647_0_0j4
  · exact n4647_0_0j5
  · exact n4647_0_0j6
  · exact n4647_0_0j7
  · exact n4647_0_0j8
  · exact n4647_0_0j9
  · exact n4647_0_0j10
private theorem n4648_0_0j0 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t0
private theorem n4648_0_0j1 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t1
private theorem n4648_0_0j2 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t2
private theorem n4648_0_0j3 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t3
private theorem n4648_0_0j5 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t5
private theorem n4648_0_0j6 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4648_0_0v (fun _ => activeSpan127) n4648_0_0t6
private theorem n4648_0_0j7 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t7
private theorem n4648_0_0j8 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t8
private theorem n4648_0_0j9 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4648_0_0v (by simp) n4648_0_0t9
private theorem n4648_0_0j4 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4648_valid endpointValue4649_valid endpointPass4648_4
private theorem n4648_0_0j10 : SpanFeatureComponent (atomOwner ⟨4648,by decide⟩) 127 (⟨144542029,226492416,by decide,by decide⟩ : ℚ) (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4648_valid endpointValue4649_valid endpointPass4648_10
theorem atomReplay4648 : Numerics.SpanFeatureBounds (atomOwner ⟨4648,by decide⟩) (atomSpan ⟨4648,by decide⟩) (atomLeft ⟨4648,by decide⟩) (atomRight ⟨4648,by decide⟩) := by
  have hs : atomSpan ⟨4648,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4648,by decide⟩ = (⟨144542029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4648,by decide⟩ = (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4648_0_0j0
  · exact n4648_0_0j1
  · exact n4648_0_0j2
  · exact n4648_0_0j3
  · exact n4648_0_0j4
  · exact n4648_0_0j5
  · exact n4648_0_0j6
  · exact n4648_0_0j7
  · exact n4648_0_0j8
  · exact n4648_0_0j9
  · exact n4648_0_0j10
private theorem n4649_0_0j0 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t0
private theorem n4649_0_0j1 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t1
private theorem n4649_0_0j2 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t2
private theorem n4649_0_0j3 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t3
private theorem n4649_0_0j5 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t5
private theorem n4649_0_0j6 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4649_0_0v (fun _ => activeSpan127) n4649_0_0t6
private theorem n4649_0_0j7 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t7
private theorem n4649_0_0j8 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t8
private theorem n4649_0_0j9 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4649_0_0v (by simp) n4649_0_0t9
private theorem n4649_0_0j4 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4649_valid endpointValue4650_valid endpointPass4649_4
private theorem n4649_0_0j10 : SpanFeatureComponent (atomOwner ⟨4649,by decide⟩) 127 (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) (⟨2091237,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4649_valid endpointValue4650_valid endpointPass4649_10
theorem atomReplay4649 : Numerics.SpanFeatureBounds (atomOwner ⟨4649,by decide⟩) (atomSpan ⟨4649,by decide⟩) (atomLeft ⟨4649,by decide⟩) (atomRight ⟨4649,by decide⟩) := by
  have hs : atomSpan ⟨4649,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4649,by decide⟩ = (⟨28908833257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4649,by decide⟩ = (⟨2091237,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4649_0_0j0
  · exact n4649_0_0j1
  · exact n4649_0_0j2
  · exact n4649_0_0j3
  · exact n4649_0_0j4
  · exact n4649_0_0j5
  · exact n4649_0_0j6
  · exact n4649_0_0j7
  · exact n4649_0_0j8
  · exact n4649_0_0j9
  · exact n4649_0_0j10
private theorem n4650_0_0j0 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t0
private theorem n4650_0_0j1 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t1
private theorem n4650_0_0j2 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t2
private theorem n4650_0_0j3 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t3
private theorem n4650_0_0j5 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t5
private theorem n4650_0_0j6 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4650_0_0v (fun _ => activeSpan127) n4650_0_0t6
private theorem n4650_0_0j7 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t7
private theorem n4650_0_0j8 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t8
private theorem n4650_0_0j9 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4650_0_0v (by simp) n4650_0_0t9
private theorem n4650_0_0j4 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4650_valid endpointValue4651_valid endpointPass4650_4
private theorem n4650_0_0j10 : SpanFeatureComponent (atomOwner ⟨4650,by decide⟩) 127 (⟨2091237,3276800,by decide,by decide⟩ : ℚ) (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4650_valid endpointValue4651_valid endpointPass4650_10
theorem atomReplay4650 : Numerics.SpanFeatureBounds (atomOwner ⟨4650,by decide⟩) (atomSpan ⟨4650,by decide⟩) (atomLeft ⟨4650,by decide⟩) (atomRight ⟨4650,by decide⟩) := by
  have hs : atomSpan ⟨4650,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4650,by decide⟩ = (⟨2091237,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4650,by decide⟩ = (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4650_0_0j0
  · exact n4650_0_0j1
  · exact n4650_0_0j2
  · exact n4650_0_0j3
  · exact n4650_0_0j4
  · exact n4650_0_0j5
  · exact n4650_0_0j6
  · exact n4650_0_0j7
  · exact n4650_0_0j8
  · exact n4650_0_0j9
  · exact n4650_0_0j10
private theorem n4651_0_0j0 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t0
private theorem n4651_0_0j1 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t1
private theorem n4651_0_0j2 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t2
private theorem n4651_0_0j3 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t3
private theorem n4651_0_0j5 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t5
private theorem n4651_0_0j6 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4651_0_0v (fun _ => activeSpan127) n4651_0_0t6
private theorem n4651_0_0j7 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t7
private theorem n4651_0_0j8 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t8
private theorem n4651_0_0j9 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4651_0_0v (by simp) n4651_0_0t9
private theorem n4651_0_0j4 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4651_valid endpointValue4652_valid endpointPass4651_4
private theorem n4651_0_0j10 : SpanFeatureComponent (atomOwner ⟨4651,by decide⟩) 127 (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4651_valid endpointValue4652_valid endpointPass4651_10
theorem atomReplay4651 : Numerics.SpanFeatureBounds (atomOwner ⟨4651,by decide⟩) (atomSpan ⟨4651,by decide⟩) (atomLeft ⟨4651,by decide⟩) (atomRight ⟨4651,by decide⟩) := by
  have hs : atomSpan ⟨4651,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4651,by decide⟩ = (⟨28909686887,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4651,by decide⟩ = (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4651_0_0j0
  · exact n4651_0_0j1
  · exact n4651_0_0j2
  · exact n4651_0_0j3
  · exact n4651_0_0j4
  · exact n4651_0_0j5
  · exact n4651_0_0j6
  · exact n4651_0_0j7
  · exact n4651_0_0j8
  · exact n4651_0_0j9
  · exact n4651_0_0j10
private theorem n4652_0_0j0 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t0
private theorem n4652_0_0j1 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t1
private theorem n4652_0_0j2 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t2
private theorem n4652_0_0j3 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t3
private theorem n4652_0_0j5 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t5
private theorem n4652_0_0j6 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4652_0_0v (fun _ => activeSpan127) n4652_0_0t6
private theorem n4652_0_0j7 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t7
private theorem n4652_0_0j8 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t8
private theorem n4652_0_0j9 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4652_0_0v (by simp) n4652_0_0t9
private theorem n4652_0_0j4 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4652_valid endpointValue4653_valid endpointPass4652_4
private theorem n4652_0_0j10 : SpanFeatureComponent (atomOwner ⟨4652,by decide⟩) 127 (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) (⟨214152139,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4652_valid endpointValue4653_valid endpointPass4652_10
theorem atomReplay4652 : Numerics.SpanFeatureBounds (atomOwner ⟨4652,by decide⟩) (atomSpan ⟨4652,by decide⟩) (atomLeft ⟨4652,by decide⟩) (atomRight ⟨4652,by decide⟩) := by
  have hs : atomSpan ⟨4652,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4652,by decide⟩ = (⟨3613764131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4652,by decide⟩ = (⟨214152139,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4652_0_0j0
  · exact n4652_0_0j1
  · exact n4652_0_0j2
  · exact n4652_0_0j3
  · exact n4652_0_0j4
  · exact n4652_0_0j5
  · exact n4652_0_0j6
  · exact n4652_0_0j7
  · exact n4652_0_0j8
  · exact n4652_0_0j9
  · exact n4652_0_0j10
private theorem n4653_0_0j0 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t0
private theorem n4653_0_0j1 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t1
private theorem n4653_0_0j2 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t2
private theorem n4653_0_0j3 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t3
private theorem n4653_0_0j5 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t5
private theorem n4653_0_0j6 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4653_0_0v (fun _ => activeSpan127) n4653_0_0t6
private theorem n4653_0_0j7 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t7
private theorem n4653_0_0j8 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t8
private theorem n4653_0_0j9 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4653_0_0v (by simp) n4653_0_0t9
private theorem n4653_0_0j4 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4653_valid endpointValue4654_valid endpointPass4653_4
private theorem n4653_0_0j10 : SpanFeatureComponent (atomOwner ⟨4653,by decide⟩) 127 (⟨214152139,335544320,by decide,by decide⟩ : ℚ) (⟨451733813,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4653_valid endpointValue4654_valid endpointPass4653_10
theorem atomReplay4653 : Numerics.SpanFeatureBounds (atomOwner ⟨4653,by decide⟩) (atomSpan ⟨4653,by decide⟩) (atomLeft ⟨4653,by decide⟩) (atomRight ⟨4653,by decide⟩) := by
  have hs : atomSpan ⟨4653,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4653,by decide⟩ = (⟨214152139,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4653,by decide⟩ = (⟨451733813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4653_0_0j0
  · exact n4653_0_0j1
  · exact n4653_0_0j2
  · exact n4653_0_0j3
  · exact n4653_0_0j4
  · exact n4653_0_0j5
  · exact n4653_0_0j6
  · exact n4653_0_0j7
  · exact n4653_0_0j8
  · exact n4653_0_0j9
  · exact n4653_0_0j10
private theorem n4654_0_0j0 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t0
private theorem n4654_0_0j1 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t1
private theorem n4654_0_0j2 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t2
private theorem n4654_0_0j3 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t3
private theorem n4654_0_0j5 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t5
private theorem n4654_0_0j6 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4654_0_0v (fun _ => activeSpan127) n4654_0_0t6
private theorem n4654_0_0j7 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t7
private theorem n4654_0_0j8 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t8
private theorem n4654_0_0j9 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4654_0_0v (by simp) n4654_0_0t9
private theorem n4654_0_0j4 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4654_valid endpointValue4655_valid endpointPass4654_4
private theorem n4654_0_0j10 : SpanFeatureComponent (atomOwner ⟨4654,by decide⟩) 127 (⟨451733813,707788800,by decide,by decide⟩ : ℚ) (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4654_valid endpointValue4655_valid endpointPass4654_10
theorem atomReplay4654 : Numerics.SpanFeatureBounds (atomOwner ⟨4654,by decide⟩) (atomSpan ⟨4654,by decide⟩) (atomLeft ⟨4654,by decide⟩) (atomRight ⟨4654,by decide⟩) := by
  have hs : atomSpan ⟨4654,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4654,by decide⟩ = (⟨451733813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4654,by decide⟩ = (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4654_0_0j0
  · exact n4654_0_0j1
  · exact n4654_0_0j2
  · exact n4654_0_0j3
  · exact n4654_0_0j4
  · exact n4654_0_0j5
  · exact n4654_0_0j6
  · exact n4654_0_0j7
  · exact n4654_0_0j8
  · exact n4654_0_0j9
  · exact n4654_0_0j10
private theorem n4655_0_0j0 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t0
private theorem n4655_0_0j1 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t1
private theorem n4655_0_0j2 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t2
private theorem n4655_0_0j3 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t3
private theorem n4655_0_0j5 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t5
private theorem n4655_0_0j6 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4655_0_0v (fun _ => activeSpan127) n4655_0_0t6
private theorem n4655_0_0j7 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t7
private theorem n4655_0_0j8 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t8
private theorem n4655_0_0j9 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4655_0_0v (by simp) n4655_0_0t9
private theorem n4655_0_0j4 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4655_valid endpointValue4656_valid endpointPass4655_4
private theorem n4655_0_0j10 : SpanFeatureComponent (atomOwner ⟨4655,by decide⟩) 127 (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) (⟨133850987,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4655_valid endpointValue4656_valid endpointPass4655_10
theorem atomReplay4655 : Numerics.SpanFeatureBounds (atomOwner ⟨4655,by decide⟩) (atomSpan ⟨4655,by decide⟩) (atomLeft ⟨4655,by decide⟩) (atomRight ⟨4655,by decide⟩) := by
  have hs : atomSpan ⟨4655,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4655,by decide⟩ = (⟨28911388843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4655,by decide⟩ = (⟨133850987,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4655_0_0j0
  · exact n4655_0_0j1
  · exact n4655_0_0j2
  · exact n4655_0_0j3
  · exact n4655_0_0j4
  · exact n4655_0_0j5
  · exact n4655_0_0j6
  · exact n4655_0_0j7
  · exact n4655_0_0j8
  · exact n4655_0_0j9
  · exact n4655_0_0j10
private theorem n4656_0_0j0 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t0
private theorem n4656_0_0j1 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t1
private theorem n4656_0_0j2 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t2
private theorem n4656_0_0j3 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t3
private theorem n4656_0_0j5 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t5
private theorem n4656_0_0j6 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4656_0_0v (fun _ => activeSpan127) n4656_0_0t6
private theorem n4656_0_0j7 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t7
private theorem n4656_0_0j8 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t8
private theorem n4656_0_0j9 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4656_0_0v (by simp) n4656_0_0t9
private theorem n4656_0_0j4 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4656_valid endpointValue4657_valid endpointPass4656_4
private theorem n4656_0_0j10 : SpanFeatureComponent (atomOwner ⟨4656,by decide⟩) 127 (⟨133850987,209715200,by decide,by decide⟩ : ℚ) (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4656_valid endpointValue4657_valid endpointPass4656_10
theorem atomReplay4656 : Numerics.SpanFeatureBounds (atomOwner ⟨4656,by decide⟩) (atomSpan ⟨4656,by decide⟩) (atomLeft ⟨4656,by decide⟩) (atomRight ⟨4656,by decide⟩) := by
  have hs : atomSpan ⟨4656,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4656,by decide⟩ = (⟨133850987,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4656,by decide⟩ = (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4656_0_0j0
  · exact n4656_0_0j1
  · exact n4656_0_0j2
  · exact n4656_0_0j3
  · exact n4656_0_0j4
  · exact n4656_0_0j5
  · exact n4656_0_0j6
  · exact n4656_0_0j7
  · exact n4656_0_0j8
  · exact n4656_0_0j9
  · exact n4656_0_0j10
private theorem n4657_0_0j0 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t0
private theorem n4657_0_0j1 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t1
private theorem n4657_0_0j2 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t2
private theorem n4657_0_0j3 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t3
private theorem n4657_0_0j5 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t5
private theorem n4657_0_0j6 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4657_0_0v (fun _ => activeSpan127) n4657_0_0t6
private theorem n4657_0_0j7 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t7
private theorem n4657_0_0j8 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t8
private theorem n4657_0_0j9 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4657_0_0v (by simp) n4657_0_0t9
private theorem n4657_0_0j4 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4657_valid endpointValue4658_valid endpointPass4657_4
private theorem n4657_0_0j10 : SpanFeatureComponent (atomOwner ⟨4657,by decide⟩) 127 (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) (⟨1411751,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4657_valid endpointValue4658_valid endpointPass4657_10
theorem atomReplay4657 : Numerics.SpanFeatureBounds (atomOwner ⟨4657,by decide⟩) (atomSpan ⟨4657,by decide⟩) (atomLeft ⟨4657,by decide⟩) (atomRight ⟨4657,by decide⟩) := by
  have hs : atomSpan ⟨4657,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4657,by decide⟩ = (⟨28912237073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4657,by decide⟩ = (⟨1411751,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4657_0_0j0
  · exact n4657_0_0j1
  · exact n4657_0_0j2
  · exact n4657_0_0j3
  · exact n4657_0_0j4
  · exact n4657_0_0j5
  · exact n4657_0_0j6
  · exact n4657_0_0j7
  · exact n4657_0_0j8
  · exact n4657_0_0j9
  · exact n4657_0_0j10
private theorem n4658_0_0j0 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t0
private theorem n4658_0_0j1 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t1
private theorem n4658_0_0j2 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t2
private theorem n4658_0_0j3 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t3
private theorem n4658_0_0j5 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t5
private theorem n4658_0_0j6 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4658_0_0v (fun _ => activeSpan127) n4658_0_0t6
private theorem n4658_0_0j7 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t7
private theorem n4658_0_0j8 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t8
private theorem n4658_0_0j9 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4658_0_0v (by simp) n4658_0_0t9
private theorem n4658_0_0j4 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4658_valid endpointValue4659_valid endpointPass4658_4
private theorem n4658_0_0j10 : SpanFeatureComponent (atomOwner ⟨4658,by decide⟩) 127 (⟨1411751,2211840,by decide,by decide⟩ : ℚ) (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4658_valid endpointValue4659_valid endpointPass4658_10
theorem atomReplay4658 : Numerics.SpanFeatureBounds (atomOwner ⟨4658,by decide⟩) (atomSpan ⟨4658,by decide⟩) (atomLeft ⟨4658,by decide⟩) (atomRight ⟨4658,by decide⟩) := by
  have hs : atomSpan ⟨4658,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4658,by decide⟩ = (⟨1411751,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4658,by decide⟩ = (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4658_0_0j0
  · exact n4658_0_0j1
  · exact n4658_0_0j2
  · exact n4658_0_0j3
  · exact n4658_0_0j4
  · exact n4658_0_0j5
  · exact n4658_0_0j6
  · exact n4658_0_0j7
  · exact n4658_0_0j8
  · exact n4658_0_0j9
  · exact n4658_0_0j10
private theorem n4659_0_0j0 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t0
private theorem n4659_0_0j1 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t1
private theorem n4659_0_0j2 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t2
private theorem n4659_0_0j3 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t3
private theorem n4659_0_0j5 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t5
private theorem n4659_0_0j6 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4659_0_0v (fun _ => activeSpan127) n4659_0_0t6
private theorem n4659_0_0j7 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t7
private theorem n4659_0_0j8 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t8
private theorem n4659_0_0j9 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4659_0_0v (by simp) n4659_0_0t9
private theorem n4659_0_0j4 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4659_valid endpointValue4660_valid endpointPass4659_4
private theorem n4659_0_0j10 : SpanFeatureComponent (atomOwner ⟨4659,by decide⟩) 127 (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4659_valid endpointValue4660_valid endpointPass4659_10
theorem atomReplay4659 : Numerics.SpanFeatureBounds (atomOwner ⟨4659,by decide⟩) (atomSpan ⟨4659,by decide⟩) (atomLeft ⟨4659,by decide⟩) (atomRight ⟨4659,by decide⟩) := by
  have hs : atomSpan ⟨4659,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4659,by decide⟩ = (⟨1070854941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4659,by decide⟩ = (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4659_0_0j0
  · exact n4659_0_0j1
  · exact n4659_0_0j2
  · exact n4659_0_0j3
  · exact n4659_0_0j4
  · exact n4659_0_0j5
  · exact n4659_0_0j6
  · exact n4659_0_0j7
  · exact n4659_0_0j8
  · exact n4659_0_0j9
  · exact n4659_0_0j10
private theorem n4660_0_0j0 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t0
private theorem n4660_0_0j1 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t1
private theorem n4660_0_0j2 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t2
private theorem n4660_0_0j3 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t3
private theorem n4660_0_0j5 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t5
private theorem n4660_0_0j6 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4660_0_0v (fun _ => activeSpan127) n4660_0_0t6
private theorem n4660_0_0j7 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t7
private theorem n4660_0_0j8 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t8
private theorem n4660_0_0j9 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4660_0_0v (by simp) n4660_0_0t9
private theorem n4660_0_0j4 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4660_valid endpointValue4661_valid endpointPass4660_4
private theorem n4660_0_0j10 : SpanFeatureComponent (atomOwner ⟨4660,by decide⟩) 127 (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4660_valid endpointValue4661_valid endpointPass4660_10
theorem atomReplay4660 : Numerics.SpanFeatureBounds (atomOwner ⟨4660,by decide⟩) (atomSpan ⟨4660,by decide⟩) (atomLeft ⟨4660,by decide⟩) (atomRight ⟨4660,by decide⟩) := by
  have hs : atomSpan ⟨4660,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4660,by decide⟩ = (⟨3614188231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4660,by decide⟩ = (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4660_0_0j0
  · exact n4660_0_0j1
  · exact n4660_0_0j2
  · exact n4660_0_0j3
  · exact n4660_0_0j4
  · exact n4660_0_0j5
  · exact n4660_0_0j6
  · exact n4660_0_0j7
  · exact n4660_0_0j8
  · exact n4660_0_0j9
  · exact n4660_0_0j10
private theorem n4661_0_0j0 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t0
private theorem n4661_0_0j1 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t1
private theorem n4661_0_0j2 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t2
private theorem n4661_0_0j3 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t3
private theorem n4661_0_0j5 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t5
private theorem n4661_0_0j6 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4661_0_0v (fun _ => activeSpan127) n4661_0_0t6
private theorem n4661_0_0j7 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t7
private theorem n4661_0_0j8 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t8
private theorem n4661_0_0j9 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4661_0_0v (by simp) n4661_0_0t9
private theorem n4661_0_0j4 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4661_valid endpointValue4662_valid endpointPass4661_4
private theorem n4661_0_0j10 : SpanFeatureComponent (atomOwner ⟨4661,by decide⟩) 127 (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) (⟨16732841,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4661_valid endpointValue4662_valid endpointPass4661_10
theorem atomReplay4661 : Numerics.SpanFeatureBounds (atomOwner ⟨4661,by decide⟩) (atomSpan ⟨4661,by decide⟩) (atomLeft ⟨4661,by decide⟩) (atomRight ⟨4661,by decide⟩) := by
  have hs : atomSpan ⟨4661,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4661,by decide⟩ = (⟨28913927797,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4661,by decide⟩ = (⟨16732841,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4661_0_0j0
  · exact n4661_0_0j1
  · exact n4661_0_0j2
  · exact n4661_0_0j3
  · exact n4661_0_0j4
  · exact n4661_0_0j5
  · exact n4661_0_0j6
  · exact n4661_0_0j7
  · exact n4661_0_0j8
  · exact n4661_0_0j9
  · exact n4661_0_0j10
private theorem n4662_0_0j0 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t0
private theorem n4662_0_0j1 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t1
private theorem n4662_0_0j2 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t2
private theorem n4662_0_0j3 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t3
private theorem n4662_0_0j5 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t5
private theorem n4662_0_0j6 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4662_0_0v (fun _ => activeSpan127) n4662_0_0t6
private theorem n4662_0_0j7 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t7
private theorem n4662_0_0j8 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t8
private theorem n4662_0_0j9 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4662_0_0v (by simp) n4662_0_0t9
private theorem n4662_0_0j4 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4662_valid endpointValue4663_valid endpointPass4662_4
private theorem n4662_0_0j10 : SpanFeatureComponent (atomOwner ⟨4662,by decide⟩) 127 (⟨16732841,26214400,by decide,by decide⟩ : ℚ) (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4662_valid endpointValue4663_valid endpointPass4662_10
theorem atomReplay4662 : Numerics.SpanFeatureBounds (atomOwner ⟨4662,by decide⟩) (atomSpan ⟨4662,by decide⟩) (atomLeft ⟨4662,by decide⟩) (atomRight ⟨4662,by decide⟩) := by
  have hs : atomSpan ⟨4662,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4662,by decide⟩ = (⟨16732841,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4662,by decide⟩ = (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4662_0_0j0
  · exact n4662_0_0j1
  · exact n4662_0_0j2
  · exact n4662_0_0j3
  · exact n4662_0_0j4
  · exact n4662_0_0j5
  · exact n4662_0_0j6
  · exact n4662_0_0j7
  · exact n4662_0_0j8
  · exact n4662_0_0j9
  · exact n4662_0_0j10
private theorem n4663_0_0j0 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t0
private theorem n4663_0_0j1 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t1
private theorem n4663_0_0j2 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t2
private theorem n4663_0_0j3 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t3
private theorem n4663_0_0j5 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t5
private theorem n4663_0_0j6 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4663_0_0v (fun _ => activeSpan127) n4663_0_0t6
private theorem n4663_0_0j7 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t7
private theorem n4663_0_0j8 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t8
private theorem n4663_0_0j9 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4663_0_0v (by simp) n4663_0_0t9
private theorem n4663_0_0j4 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4663_valid endpointValue4664_valid endpointPass4663_4
private theorem n4663_0_0j10 : SpanFeatureComponent (atomOwner ⟨4663,by decide⟩) 127 (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4663_valid endpointValue4664_valid endpointPass4663_10
theorem atomReplay4663 : Numerics.SpanFeatureBounds (atomOwner ⟨4663,by decide⟩) (atomSpan ⟨4663,by decide⟩) (atomLeft ⟨4663,by decide⟩) (atomRight ⟨4663,by decide⟩) := by
  have hs : atomSpan ⟨4663,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4663,by decide⟩ = (⟨5782954039,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4663,by decide⟩ = (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4663_0_0j0
  · exact n4663_0_0j1
  · exact n4663_0_0j2
  · exact n4663_0_0j3
  · exact n4663_0_0j4
  · exact n4663_0_0j5
  · exact n4663_0_0j6
  · exact n4663_0_0j7
  · exact n4663_0_0j8
  · exact n4663_0_0j9
  · exact n4663_0_0j10
private theorem n4664_0_0j0 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t0
private theorem n4664_0_0j1 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t1
private theorem n4664_0_0j2 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t2
private theorem n4664_0_0j3 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t3
private theorem n4664_0_0j5 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t5
private theorem n4664_0_0j6 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4664_0_0v (fun _ => activeSpan127) n4664_0_0t6
private theorem n4664_0_0j7 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t7
private theorem n4664_0_0j8 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t8
private theorem n4664_0_0j9 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4664_0_0v (by simp) n4664_0_0t9
private theorem n4664_0_0j4 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4664_valid endpointValue4665_valid endpointPass4664_4
private theorem n4664_0_0j10 : SpanFeatureComponent (atomOwner ⟨4664,by decide⟩) 127 (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4664_valid endpointValue4665_valid endpointPass4664_10
theorem atomReplay4664 : Numerics.SpanFeatureBounds (atomOwner ⟨4664,by decide⟩) (atomSpan ⟨4664,by decide⟩) (atomLeft ⟨4664,by decide⟩) (atomRight ⟨4664,by decide⟩) := by
  have hs : atomSpan ⟨4664,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4664,by decide⟩ = (⟨3614398829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4664,by decide⟩ = (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4664_0_0j0
  · exact n4664_0_0j1
  · exact n4664_0_0j2
  · exact n4664_0_0j3
  · exact n4664_0_0j4
  · exact n4664_0_0j5
  · exact n4664_0_0j6
  · exact n4664_0_0j7
  · exact n4664_0_0j8
  · exact n4664_0_0j9
  · exact n4664_0_0j10
private theorem n4665_0_0j0 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t0
private theorem n4665_0_0j1 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t1
private theorem n4665_0_0j2 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t2
private theorem n4665_0_0j3 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t3
private theorem n4665_0_0j5 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t5
private theorem n4665_0_0j6 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4665_0_0v (fun _ => activeSpan127) n4665_0_0t6
private theorem n4665_0_0j7 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t7
private theorem n4665_0_0j8 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t8
private theorem n4665_0_0j9 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4665_0_0v (by simp) n4665_0_0t9
private theorem n4665_0_0j4 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4665_valid endpointValue4666_valid endpointPass4665_4
private theorem n4665_0_0j10 : SpanFeatureComponent (atomOwner ⟨4665,by decide⟩) 127 (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) (⟨56476621,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4665_valid endpointValue4666_valid endpointPass4665_10
theorem atomReplay4665 : Numerics.SpanFeatureBounds (atomOwner ⟨4665,by decide⟩) (atomSpan ⟨4665,by decide⟩) (atomLeft ⟨4665,by decide⟩) (atomRight ⟨4665,by decide⟩) := by
  have hs : atomSpan ⟨4665,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4665,by decide⟩ = (⟨1070948539,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4665,by decide⟩ = (⟨56476621,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4665_0_0j0
  · exact n4665_0_0j1
  · exact n4665_0_0j2
  · exact n4665_0_0j3
  · exact n4665_0_0j4
  · exact n4665_0_0j5
  · exact n4665_0_0j6
  · exact n4665_0_0j7
  · exact n4665_0_0j8
  · exact n4665_0_0j9
  · exact n4665_0_0j10
private theorem n4666_0_0j0 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t0
private theorem n4666_0_0j1 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t1
private theorem n4666_0_0j2 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t2
private theorem n4666_0_0j3 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t3
private theorem n4666_0_0j5 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t5
private theorem n4666_0_0j6 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4666_0_0v (fun _ => activeSpan127) n4666_0_0t6
private theorem n4666_0_0j7 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t7
private theorem n4666_0_0j8 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t8
private theorem n4666_0_0j9 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4666_0_0v (by simp) n4666_0_0t9
private theorem n4666_0_0j4 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4666_valid endpointValue4667_valid endpointPass4666_4
private theorem n4666_0_0j10 : SpanFeatureComponent (atomOwner ⟨4666,by decide⟩) 127 (⟨56476621,88473600,by decide,by decide⟩ : ℚ) (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4666_valid endpointValue4667_valid endpointPass4666_10
theorem atomReplay4666 : Numerics.SpanFeatureBounds (atomOwner ⟨4666,by decide⟩) (atomSpan ⟨4666,by decide⟩) (atomLeft ⟨4666,by decide⟩) (atomRight ⟨4666,by decide⟩) := by
  have hs : atomSpan ⟨4666,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4666,by decide⟩ = (⟨56476621,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4666,by decide⟩ = (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4666_0_0j0
  · exact n4666_0_0j1
  · exact n4666_0_0j2
  · exact n4666_0_0j3
  · exact n4666_0_0j4
  · exact n4666_0_0j5
  · exact n4666_0_0j6
  · exact n4666_0_0j7
  · exact n4666_0_0j8
  · exact n4666_0_0j9
  · exact n4666_0_0j10
private theorem n4667_0_0j0 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t0
private theorem n4667_0_0j1 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t1
private theorem n4667_0_0j2 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t2
private theorem n4667_0_0j3 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t3
private theorem n4667_0_0j5 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t5
private theorem n4667_0_0j6 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4667_0_0v (fun _ => activeSpan127) n4667_0_0t6
private theorem n4667_0_0j7 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t7
private theorem n4667_0_0j8 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t8
private theorem n4667_0_0j9 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4667_0_0v (by simp) n4667_0_0t9
private theorem n4667_0_0j4 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4667_valid endpointValue4668_valid endpointPass4667_4
private theorem n4667_0_0j10 : SpanFeatureComponent (atomOwner ⟨4667,by decide⟩) 127 (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) (⟨26774877,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4667_valid endpointValue4668_valid endpointPass4667_10
theorem atomReplay4667 : Numerics.SpanFeatureBounds (atomOwner ⟨4667,by decide⟩) (atomSpan ⟨4667,by decide⟩) (atomLeft ⟨4667,by decide⟩) (atomRight ⟨4667,by decide⟩) := by
  have hs : atomSpan ⟨4667,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4667,by decide⟩ = (⟨28916448823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4667,by decide⟩ = (⟨26774877,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4667_0_0j0
  · exact n4667_0_0j1
  · exact n4667_0_0j2
  · exact n4667_0_0j3
  · exact n4667_0_0j4
  · exact n4667_0_0j5
  · exact n4667_0_0j6
  · exact n4667_0_0j7
  · exact n4667_0_0j8
  · exact n4667_0_0j9
  · exact n4667_0_0j10
private theorem n4668_0_0j0 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t0
private theorem n4668_0_0j1 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t1
private theorem n4668_0_0j2 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t2
private theorem n4668_0_0j3 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t3
private theorem n4668_0_0j5 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t5
private theorem n4668_0_0j6 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4668_0_0v (fun _ => activeSpan127) n4668_0_0t6
private theorem n4668_0_0j7 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t7
private theorem n4668_0_0j8 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t8
private theorem n4668_0_0j9 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4668_0_0v (by simp) n4668_0_0t9
private theorem n4668_0_0j4 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4668_valid endpointValue4669_valid endpointPass4668_4
private theorem n4668_0_0j10 : SpanFeatureComponent (atomOwner ⟨4668,by decide⟩) 127 (⟨26774877,41943040,by decide,by decide⟩ : ℚ) (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4668_valid endpointValue4669_valid endpointPass4668_10
theorem atomReplay4668 : Numerics.SpanFeatureBounds (atomOwner ⟨4668,by decide⟩) (atomSpan ⟨4668,by decide⟩) (atomLeft ⟨4668,by decide⟩) (atomRight ⟨4668,by decide⟩) := by
  have hs : atomSpan ⟨4668,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4668,by decide⟩ = (⟨26774877,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4668,by decide⟩ = (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4668_0_0j0
  · exact n4668_0_0j1
  · exact n4668_0_0j2
  · exact n4668_0_0j3
  · exact n4668_0_0j4
  · exact n4668_0_0j5
  · exact n4668_0_0j6
  · exact n4668_0_0j7
  · exact n4668_0_0j8
  · exact n4668_0_0j9
  · exact n4668_0_0j10
private theorem n4669_0_0j0 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t0
private theorem n4669_0_0j1 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t1
private theorem n4669_0_0j2 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t2
private theorem n4669_0_0j3 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t3
private theorem n4669_0_0j5 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t5
private theorem n4669_0_0j6 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4669_0_0v (fun _ => activeSpan127) n4669_0_0t6
private theorem n4669_0_0j7 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t7
private theorem n4669_0_0j8 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t8
private theorem n4669_0_0j9 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4669_0_0v (by simp) n4669_0_0t9
private theorem n4669_0_0j4 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4669_valid endpointValue4670_valid endpointPass4669_4
private theorem n4669_0_0j10 : SpanFeatureComponent (atomOwner ⟨4669,by decide⟩) 127 (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) (⟨451839097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4669_valid endpointValue4670_valid endpointPass4669_10
theorem atomReplay4669 : Numerics.SpanFeatureBounds (atomOwner ⟨4669,by decide⟩) (atomSpan ⟨4669,by decide⟩) (atomLeft ⟨4669,by decide⟩) (atomRight ⟨4669,by decide⟩) := by
  have hs : atomSpan ⟨4669,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4669,by decide⟩ = (⟨28917284957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4669,by decide⟩ = (⟨451839097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4669_0_0j0
  · exact n4669_0_0j1
  · exact n4669_0_0j2
  · exact n4669_0_0j3
  · exact n4669_0_0j4
  · exact n4669_0_0j5
  · exact n4669_0_0j6
  · exact n4669_0_0j7
  · exact n4669_0_0j8
  · exact n4669_0_0j9
  · exact n4669_0_0j10
private theorem n4670_0_0j0 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t0
private theorem n4670_0_0j1 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t1
private theorem n4670_0_0j2 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t2
private theorem n4670_0_0j3 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t3
private theorem n4670_0_0j5 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t5
private theorem n4670_0_0j6 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4670_0_0v (fun _ => activeSpan127) n4670_0_0t6
private theorem n4670_0_0j7 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t7
private theorem n4670_0_0j8 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t8
private theorem n4670_0_0j9 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4670_0_0v (by simp) n4670_0_0t9
private theorem n4670_0_0j4 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4670_valid endpointValue4671_valid endpointPass4670_4
private theorem n4670_0_0j10 : SpanFeatureComponent (atomOwner ⟨4670,by decide⟩) 127 (⟨451839097,707788800,by decide,by decide⟩ : ℚ) (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4670_valid endpointValue4671_valid endpointPass4670_10
theorem atomReplay4670 : Numerics.SpanFeatureBounds (atomOwner ⟨4670,by decide⟩) (atomSpan ⟨4670,by decide⟩) (atomLeft ⟨4670,by decide⟩) (atomRight ⟨4670,by decide⟩) := by
  have hs : atomSpan ⟨4670,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4670,by decide⟩ = (⟨451839097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4670,by decide⟩ = (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4670_0_0j0
  · exact n4670_0_0j1
  · exact n4670_0_0j2
  · exact n4670_0_0j3
  · exact n4670_0_0j4
  · exact n4670_0_0j5
  · exact n4670_0_0j6
  · exact n4670_0_0j7
  · exact n4670_0_0j8
  · exact n4670_0_0j9
  · exact n4670_0_0j10
private theorem n4671_0_0j0 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t0
private theorem n4671_0_0j1 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t1
private theorem n4671_0_0j2 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t2
private theorem n4671_0_0j3 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t3
private theorem n4671_0_0j5 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t5
private theorem n4671_0_0j6 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4671_0_0v (fun _ => activeSpan127) n4671_0_0t6
private theorem n4671_0_0j7 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t7
private theorem n4671_0_0j8 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t8
private theorem n4671_0_0j9 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4671_0_0v (by simp) n4671_0_0t9
private theorem n4671_0_0j4 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4671_valid endpointValue4672_valid endpointPass4671_4
private theorem n4671_0_0j10 : SpanFeatureComponent (atomOwner ⟨4671,by decide⟩) 127 (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4671_valid endpointValue4672_valid endpointPass4671_10
theorem atomReplay4671 : Numerics.SpanFeatureBounds (atomOwner ⟨4671,by decide⟩) (atomSpan ⟨4671,by decide⟩) (atomLeft ⟨4671,by decide⟩) (atomRight ⟨4671,by decide⟩) := by
  have hs : atomSpan ⟨4671,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4671,by decide⟩ = (⟨1071041441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4671,by decide⟩ = (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4671_0_0j0
  · exact n4671_0_0j1
  · exact n4671_0_0j2
  · exact n4671_0_0j3
  · exact n4671_0_0j4
  · exact n4671_0_0j5
  · exact n4671_0_0j6
  · exact n4671_0_0j7
  · exact n4671_0_0j8
  · exact n4671_0_0j9
  · exact n4671_0_0j10

theorem replayPart145 : CoversIndices AtomReplayed 4640 4672 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4640 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4640
  · intro h
    exact atomReplay4641
  · intro h
    exact atomReplay4642
  · intro h
    exact atomReplay4643
  · intro h
    exact atomReplay4644
  · intro h
    exact atomReplay4645
  · intro h
    exact atomReplay4646
  · intro h
    exact atomReplay4647
  · intro h
    exact atomReplay4648
  · intro h
    exact atomReplay4649
  · intro h
    exact atomReplay4650
  · intro h
    exact atomReplay4651
  · intro h
    exact atomReplay4652
  · intro h
    exact atomReplay4653
  · intro h
    exact atomReplay4654
  · intro h
    exact atomReplay4655
  · intro h
    exact atomReplay4656
  · intro h
    exact atomReplay4657
  · intro h
    exact atomReplay4658
  · intro h
    exact atomReplay4659
  · intro h
    exact atomReplay4660
  · intro h
    exact atomReplay4661
  · intro h
    exact atomReplay4662
  · intro h
    exact atomReplay4663
  · intro h
    exact atomReplay4664
  · intro h
    exact atomReplay4665
  · intro h
    exact atomReplay4666
  · intro h
    exact atomReplay4667
  · intro h
    exact atomReplay4668
  · intro h
    exact atomReplay4669
  · intro h
    exact atomReplay4670
  · intro h
    exact atomReplay4671
end Frankl.CertificateFeature
