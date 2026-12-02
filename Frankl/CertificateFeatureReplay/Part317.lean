import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part317
import Frankl.CertificateFeatureReplay.Part315
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10144_0_0j0 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t0
private theorem n10144_0_0j1 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t1
private theorem n10144_0_0j2 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t2
private theorem n10144_0_0j3 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t3
private theorem n10144_0_0j5 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t5
private theorem n10144_0_0j6 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10144_0_0v (fun _ => activeSpan136) n10144_0_0t6
private theorem n10144_0_0j7 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t7
private theorem n10144_0_0j8 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t8
private theorem n10144_0_0j9 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10144_0_0v (by simp) n10144_0_0t9
private theorem n10144_0_0j4 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10144_valid endpointValue10145_valid endpointPass10144_4
private theorem n10144_0_0j10 : SpanFeatureComponent (atomOwner ⟨10144,by decide⟩) 136 (⟨484175213,707788800,by decide,by decide⟩ : ℚ) (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10144_valid endpointValue10145_valid endpointPass10144_10
theorem atomReplay10144 : Numerics.SpanFeatureBounds (atomOwner ⟨10144,by decide⟩) (atomSpan ⟨10144,by decide⟩) (atomLeft ⟨10144,by decide⟩) (atomRight ⟨10144,by decide⟩) := by
  have hs : atomSpan ⟨10144,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10144,by decide⟩ = (⟨484175213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10144,by decide⟩ = (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10144_0_0j0
  · exact n10144_0_0j1
  · exact n10144_0_0j2
  · exact n10144_0_0j3
  · exact n10144_0_0j4
  · exact n10144_0_0j5
  · exact n10144_0_0j6
  · exact n10144_0_0j7
  · exact n10144_0_0j8
  · exact n10144_0_0j9
  · exact n10144_0_0j10
private theorem n10145_0_0j0 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t0
private theorem n10145_0_0j1 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t1
private theorem n10145_0_0j2 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t2
private theorem n10145_0_0j3 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t3
private theorem n10145_0_0j5 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t5
private theorem n10145_0_0j6 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10145_0_0v (fun _ => activeSpan136) n10145_0_0t6
private theorem n10145_0_0j7 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t7
private theorem n10145_0_0j8 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t8
private theorem n10145_0_0j9 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10145_0_0v (by simp) n10145_0_0t9
private theorem n10145_0_0j4 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10145_valid endpointValue10146_valid endpointPass10145_4
private theorem n10145_0_0j10 : SpanFeatureComponent (atomOwner ⟨10145,by decide⟩) 136 (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) (⟨143462587,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10145_valid endpointValue10146_valid endpointPass10145_10
theorem atomReplay10145 : Numerics.SpanFeatureBounds (atomOwner ⟨10145,by decide⟩) (atomSpan ⟨10145,by decide⟩) (atomLeft ⟨10145,by decide⟩) (atomRight ⟨10145,by decide⟩) := by
  have hs : atomSpan ⟨10145,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10145,by decide⟩ = (⟨30987566731,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10145,by decide⟩ = (⟨143462587,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10145_0_0j0
  · exact n10145_0_0j1
  · exact n10145_0_0j2
  · exact n10145_0_0j3
  · exact n10145_0_0j4
  · exact n10145_0_0j5
  · exact n10145_0_0j6
  · exact n10145_0_0j7
  · exact n10145_0_0j8
  · exact n10145_0_0j9
  · exact n10145_0_0j10
private theorem n10146_0_0j0 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t0
private theorem n10146_0_0j1 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t1
private theorem n10146_0_0j2 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t2
private theorem n10146_0_0j3 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t3
private theorem n10146_0_0j5 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t5
private theorem n10146_0_0j6 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10146_0_0v (fun _ => activeSpan136) n10146_0_0t6
private theorem n10146_0_0j7 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t7
private theorem n10146_0_0j8 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t8
private theorem n10146_0_0j9 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10146_0_0v (by simp) n10146_0_0t9
private theorem n10146_0_0j4 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10146_valid endpointValue10147_valid endpointPass10146_4
private theorem n10146_0_0j10 : SpanFeatureComponent (atomOwner ⟨10146,by decide⟩) 136 (⟨143462587,209715200,by decide,by decide⟩ : ℚ) (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10146_valid endpointValue10147_valid endpointPass10146_10
theorem atomReplay10146 : Numerics.SpanFeatureBounds (atomOwner ⟨10146,by decide⟩) (atomSpan ⟨10146,by decide⟩) (atomLeft ⟨10146,by decide⟩) (atomRight ⟨10146,by decide⟩) := by
  have hs : atomSpan ⟨10146,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10146,by decide⟩ = (⟨143462587,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10146,by decide⟩ = (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10146_0_0j0
  · exact n10146_0_0j1
  · exact n10146_0_0j2
  · exact n10146_0_0j3
  · exact n10146_0_0j4
  · exact n10146_0_0j5
  · exact n10146_0_0j6
  · exact n10146_0_0j7
  · exact n10146_0_0j8
  · exact n10146_0_0j9
  · exact n10146_0_0j10
private theorem n10147_0_0j0 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t0
private theorem n10147_0_0j1 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t1
private theorem n10147_0_0j2 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t2
private theorem n10147_0_0j3 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t3
private theorem n10147_0_0j5 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t5
private theorem n10147_0_0j6 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10147_0_0v (fun _ => activeSpan136) n10147_0_0t6
private theorem n10147_0_0j7 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t7
private theorem n10147_0_0j8 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t8
private theorem n10147_0_0j9 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10147_0_0v (by simp) n10147_0_0t9
private theorem n10147_0_0j4 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10147_valid endpointValue10148_valid endpointPass10147_4
private theorem n10147_0_0j10 : SpanFeatureComponent (atomOwner ⟨10147,by decide⟩) 136 (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) (⟨7565581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10147_valid endpointValue10148_valid endpointPass10147_10
theorem atomReplay10147 : Numerics.SpanFeatureBounds (atomOwner ⟨10147,by decide⟩) (atomSpan ⟨10147,by decide⟩) (atomLeft ⟨10147,by decide⟩) (atomRight ⟨10147,by decide⟩) := by
  have hs : atomSpan ⟨10147,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10147,by decide⟩ = (⟨30988269809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10147,by decide⟩ = (⟨7565581,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10147_0_0j0
  · exact n10147_0_0j1
  · exact n10147_0_0j2
  · exact n10147_0_0j3
  · exact n10147_0_0j4
  · exact n10147_0_0j5
  · exact n10147_0_0j6
  · exact n10147_0_0j7
  · exact n10147_0_0j8
  · exact n10147_0_0j9
  · exact n10147_0_0j10
private theorem n10148_0_0j0 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t0
private theorem n10148_0_0j1 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t1
private theorem n10148_0_0j2 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t2
private theorem n10148_0_0j3 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t3
private theorem n10148_0_0j5 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t5
private theorem n10148_0_0j6 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10148_0_0v (fun _ => activeSpan136) n10148_0_0t6
private theorem n10148_0_0j7 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t7
private theorem n10148_0_0j8 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t8
private theorem n10148_0_0j9 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10148_0_0v (by simp) n10148_0_0t9
private theorem n10148_0_0j4 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10148_valid endpointValue10149_valid endpointPass10148_4
private theorem n10148_0_0j10 : SpanFeatureComponent (atomOwner ⟨10148,by decide⟩) 136 (⟨7565581,11059200,by decide,by decide⟩ : ℚ) (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10148_valid endpointValue10149_valid endpointPass10148_10
theorem atomReplay10148 : Numerics.SpanFeatureBounds (atomOwner ⟨10148,by decide⟩) (atomSpan ⟨10148,by decide⟩) (atomLeft ⟨10148,by decide⟩) (atomRight ⟨10148,by decide⟩) := by
  have hs : atomSpan ⟨10148,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10148,by decide⟩ = (⟨7565581,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10148,by decide⟩ = (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10148_0_0j0
  · exact n10148_0_0j1
  · exact n10148_0_0j2
  · exact n10148_0_0j3
  · exact n10148_0_0j4
  · exact n10148_0_0j5
  · exact n10148_0_0j6
  · exact n10148_0_0j7
  · exact n10148_0_0j8
  · exact n10148_0_0j9
  · exact n10148_0_0j10
private theorem n10149_0_0j0 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t0
private theorem n10149_0_0j1 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t1
private theorem n10149_0_0j2 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t2
private theorem n10149_0_0j3 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t3
private theorem n10149_0_0j5 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t5
private theorem n10149_0_0j6 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10149_0_0v (fun _ => activeSpan136) n10149_0_0t6
private theorem n10149_0_0j7 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t7
private theorem n10149_0_0j8 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t8
private theorem n10149_0_0j9 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10149_0_0v (by simp) n10149_0_0t9
private theorem n10149_0_0j4 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10149_valid endpointValue10150_valid endpointPass10149_4
private theorem n10149_0_0j10 : SpanFeatureComponent (atomOwner ⟨10149,by decide⟩) 136 (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10149_valid endpointValue10150_valid endpointPass10149_10
theorem atomReplay10149 : Numerics.SpanFeatureBounds (atomOwner ⟨10149,by decide⟩) (atomSpan ⟨10149,by decide⟩) (atomLeft ⟨10149,by decide⟩) (atomRight ⟨10149,by decide⟩) := by
  have hs : atomSpan ⟨10149,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10149,by decide⟩ = (⟨1147739581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10149,by decide⟩ = (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10149_0_0j0
  · exact n10149_0_0j1
  · exact n10149_0_0j2
  · exact n10149_0_0j3
  · exact n10149_0_0j4
  · exact n10149_0_0j5
  · exact n10149_0_0j6
  · exact n10149_0_0j7
  · exact n10149_0_0j8
  · exact n10149_0_0j9
  · exact n10149_0_0j10
private theorem n10150_0_0j0 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t0
private theorem n10150_0_0j1 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t1
private theorem n10150_0_0j2 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t2
private theorem n10150_0_0j3 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t3
private theorem n10150_0_0j5 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t5
private theorem n10150_0_0j6 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10150_0_0v (fun _ => activeSpan136) n10150_0_0t6
private theorem n10150_0_0j7 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t7
private theorem n10150_0_0j8 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t8
private theorem n10150_0_0j9 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10150_0_0v (by simp) n10150_0_0t9
private theorem n10150_0_0j4 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10150_valid endpointValue10151_valid endpointPass10150_4
private theorem n10150_0_0j10 : SpanFeatureComponent (atomOwner ⟨10150,by decide⟩) 136 (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10150_valid endpointValue10151_valid endpointPass10150_10
theorem atomReplay10150 : Numerics.SpanFeatureBounds (atomOwner ⟨10150,by decide⟩) (atomSpan ⟨10150,by decide⟩) (atomLeft ⟨10150,by decide⟩) (atomRight ⟨10150,by decide⟩) := by
  have hs : atomSpan ⟨10150,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10150,by decide⟩ = (⟨3873664567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10150,by decide⟩ = (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10150_0_0j0
  · exact n10150_0_0j1
  · exact n10150_0_0j2
  · exact n10150_0_0j3
  · exact n10150_0_0j4
  · exact n10150_0_0j5
  · exact n10150_0_0j6
  · exact n10150_0_0j7
  · exact n10150_0_0j8
  · exact n10150_0_0j9
  · exact n10150_0_0j10
private theorem n10151_0_0j0 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t0
private theorem n10151_0_0j1 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t1
private theorem n10151_0_0j2 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t2
private theorem n10151_0_0j3 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t3
private theorem n10151_0_0j5 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t5
private theorem n10151_0_0j6 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10151_0_0v (fun _ => activeSpan136) n10151_0_0t6
private theorem n10151_0_0j7 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t7
private theorem n10151_0_0j8 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t8
private theorem n10151_0_0j9 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10151_0_0v (by simp) n10151_0_0t9
private theorem n10151_0_0j4 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10151_valid endpointValue10152_valid endpointPass10151_4
private theorem n10151_0_0j10 : SpanFeatureComponent (atomOwner ⟨10151,by decide⟩) 136 (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) (⟨17934033,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10151_valid endpointValue10152_valid endpointPass10151_10
theorem atomReplay10151 : Numerics.SpanFeatureBounds (atomOwner ⟨10151,by decide⟩) (atomSpan ⟨10151,by decide⟩) (atomLeft ⟨10151,by decide⟩) (atomRight ⟨10151,by decide⟩) := by
  have hs : atomSpan ⟨10151,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10151,by decide⟩ = (⟨30989663317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10151,by decide⟩ = (⟨17934033,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10151_0_0j0
  · exact n10151_0_0j1
  · exact n10151_0_0j2
  · exact n10151_0_0j3
  · exact n10151_0_0j4
  · exact n10151_0_0j5
  · exact n10151_0_0j6
  · exact n10151_0_0j7
  · exact n10151_0_0j8
  · exact n10151_0_0j9
  · exact n10151_0_0j10
private theorem n10152_0_0j0 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t0
private theorem n10152_0_0j1 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t1
private theorem n10152_0_0j2 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t2
private theorem n10152_0_0j3 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t3
private theorem n10152_0_0j5 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t5
private theorem n10152_0_0j6 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10152_0_0v (fun _ => activeSpan136) n10152_0_0t6
private theorem n10152_0_0j7 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t7
private theorem n10152_0_0j8 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t8
private theorem n10152_0_0j9 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10152_0_0v (by simp) n10152_0_0t9
private theorem n10152_0_0j4 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10152_valid endpointValue10153_valid endpointPass10152_4
private theorem n10152_0_0j10 : SpanFeatureComponent (atomOwner ⟨10152,by decide⟩) 136 (⟨17934033,26214400,by decide,by decide⟩ : ℚ) (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10152_valid endpointValue10153_valid endpointPass10152_10
theorem atomReplay10152 : Numerics.SpanFeatureBounds (atomOwner ⟨10152,by decide⟩) (atomSpan ⟨10152,by decide⟩) (atomLeft ⟨10152,by decide⟩) (atomRight ⟨10152,by decide⟩) := by
  have hs : atomSpan ⟨10152,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10152,by decide⟩ = (⟨17934033,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10152,by decide⟩ = (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10152_0_0j0
  · exact n10152_0_0j1
  · exact n10152_0_0j2
  · exact n10152_0_0j3
  · exact n10152_0_0j4
  · exact n10152_0_0j5
  · exact n10152_0_0j6
  · exact n10152_0_0j7
  · exact n10152_0_0j8
  · exact n10152_0_0j9
  · exact n10152_0_0j10
private theorem n10153_0_0j0 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t0
private theorem n10153_0_0j1 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t1
private theorem n10153_0_0j2 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t2
private theorem n10153_0_0j3 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t3
private theorem n10153_0_0j5 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t5
private theorem n10153_0_0j6 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10153_0_0v (fun _ => activeSpan136) n10153_0_0t6
private theorem n10153_0_0j7 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t7
private theorem n10153_0_0j8 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t8
private theorem n10153_0_0j9 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10153_0_0v (by simp) n10153_0_0t9
private theorem n10153_0_0j4 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10153_valid endpointValue10154_valid endpointPass10153_4
private theorem n10153_0_0j10 : SpanFeatureComponent (atomOwner ⟨10153,by decide⟩) 136 (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10153_valid endpointValue10154_valid endpointPass10153_10
theorem atomReplay10153 : Numerics.SpanFeatureBounds (atomOwner ⟨10153,by decide⟩) (atomSpan ⟨10153,by decide⟩) (atomLeft ⟨10153,by decide⟩) (atomRight ⟨10153,by decide⟩) := by
  have hs : atomSpan ⟨10153,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10153,by decide⟩ = (⟨30990353651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10153,by decide⟩ = (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10153_0_0j0
  · exact n10153_0_0j1
  · exact n10153_0_0j2
  · exact n10153_0_0j3
  · exact n10153_0_0j4
  · exact n10153_0_0j5
  · exact n10153_0_0j6
  · exact n10153_0_0j7
  · exact n10153_0_0j8
  · exact n10153_0_0j9
  · exact n10153_0_0j10
private theorem n10154_0_0j0 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t0
private theorem n10154_0_0j1 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t1
private theorem n10154_0_0j2 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t2
private theorem n10154_0_0j3 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t3
private theorem n10154_0_0j5 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t5
private theorem n10154_0_0j6 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10154_0_0v (fun _ => activeSpan136) n10154_0_0t6
private theorem n10154_0_0j7 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t7
private theorem n10154_0_0j8 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t8
private theorem n10154_0_0j9 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10154_0_0v (by simp) n10154_0_0t9
private theorem n10154_0_0j4 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10154_valid endpointValue10155_valid endpointPass10154_4
private theorem n10154_0_0j10 : SpanFeatureComponent (atomOwner ⟨10154,by decide⟩) 136 (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10154_valid endpointValue10155_valid endpointPass10154_10
theorem atomReplay10154 : Numerics.SpanFeatureBounds (atomOwner ⟨10154,by decide⟩) (atomSpan ⟨10154,by decide⟩) (atomLeft ⟨10154,by decide⟩) (atomRight ⟨10154,by decide⟩) := by
  have hs : atomSpan ⟨10154,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10154,by decide⟩ = (⟨3873837149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10154,by decide⟩ = (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10154_0_0j0
  · exact n10154_0_0j1
  · exact n10154_0_0j2
  · exact n10154_0_0j3
  · exact n10154_0_0j4
  · exact n10154_0_0j5
  · exact n10154_0_0j6
  · exact n10154_0_0j7
  · exact n10154_0_0j8
  · exact n10154_0_0j9
  · exact n10154_0_0j10
private theorem n10155_0_0j0 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t0
private theorem n10155_0_0j1 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t1
private theorem n10155_0_0j2 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t2
private theorem n10155_0_0j3 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t3
private theorem n10155_0_0j5 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t5
private theorem n10155_0_0j6 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10155_0_0v (fun _ => activeSpan136) n10155_0_0t6
private theorem n10155_0_0j7 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t7
private theorem n10155_0_0j8 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t8
private theorem n10155_0_0j9 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10155_0_0v (by simp) n10155_0_0t9
private theorem n10155_0_0j4 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10155_valid endpointValue10156_valid endpointPass10155_4
private theorem n10155_0_0j10 : SpanFeatureComponent (atomOwner ⟨10155,by decide⟩) 136 (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) (⟨60530041,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10155_valid endpointValue10156_valid endpointPass10155_10
theorem atomReplay10155 : Numerics.SpanFeatureBounds (atomOwner ⟨10155,by decide⟩) (atomSpan ⟨10155,by decide⟩) (atomLeft ⟨10155,by decide⟩) (atomRight ⟨10155,by decide⟩) := by
  have hs : atomSpan ⟨10155,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10155,by decide⟩ = (⟨1147816283,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10155,by decide⟩ = (⟨60530041,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10155_0_0j0
  · exact n10155_0_0j1
  · exact n10155_0_0j2
  · exact n10155_0_0j3
  · exact n10155_0_0j4
  · exact n10155_0_0j5
  · exact n10155_0_0j6
  · exact n10155_0_0j7
  · exact n10155_0_0j8
  · exact n10155_0_0j9
  · exact n10155_0_0j10
private theorem n10156_0_0j0 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t0
private theorem n10156_0_0j1 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t1
private theorem n10156_0_0j2 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t2
private theorem n10156_0_0j3 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t3
private theorem n10156_0_0j5 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t5
private theorem n10156_0_0j6 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10156_0_0v (fun _ => activeSpan136) n10156_0_0t6
private theorem n10156_0_0j7 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t7
private theorem n10156_0_0j8 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t8
private theorem n10156_0_0j9 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10156_0_0v (by simp) n10156_0_0t9
private theorem n10156_0_0j4 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10156_valid endpointValue10157_valid endpointPass10156_4
private theorem n10156_0_0j10 : SpanFeatureComponent (atomOwner ⟨10156,by decide⟩) 136 (⟨60530041,88473600,by decide,by decide⟩ : ℚ) (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10156_valid endpointValue10157_valid endpointPass10156_10
theorem atomReplay10156 : Numerics.SpanFeatureBounds (atomOwner ⟨10156,by decide⟩) (atomSpan ⟨10156,by decide⟩) (atomLeft ⟨10156,by decide⟩) (atomRight ⟨10156,by decide⟩) := by
  have hs : atomSpan ⟨10156,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10156,by decide⟩ = (⟨60530041,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10156,by decide⟩ = (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10156_0_0j0
  · exact n10156_0_0j1
  · exact n10156_0_0j2
  · exact n10156_0_0j3
  · exact n10156_0_0j4
  · exact n10156_0_0j5
  · exact n10156_0_0j6
  · exact n10156_0_0j7
  · exact n10156_0_0j8
  · exact n10156_0_0j9
  · exact n10156_0_0j10
private theorem n10157_0_0j0 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t0
private theorem n10157_0_0j1 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t1
private theorem n10157_0_0j2 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t2
private theorem n10157_0_0j3 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t3
private theorem n10157_0_0j5 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t5
private theorem n10157_0_0j6 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10157_0_0v (fun _ => activeSpan136) n10157_0_0t6
private theorem n10157_0_0j7 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t7
private theorem n10157_0_0j8 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t8
private theorem n10157_0_0j9 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10157_0_0v (by simp) n10157_0_0t9
private theorem n10157_0_0j4 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10157_valid endpointValue10158_valid endpointPass10157_4
private theorem n10157_0_0j10 : SpanFeatureComponent (atomOwner ⟨10157,by decide⟩) 136 (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) (⟨143481761,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10157_valid endpointValue10158_valid endpointPass10157_10
theorem atomReplay10157 : Numerics.SpanFeatureBounds (atomOwner ⟨10157,by decide⟩) (atomSpan ⟨10157,by decide⟩) (atomLeft ⟨10157,by decide⟩) (atomRight ⟨10157,by decide⟩) := by
  have hs : atomSpan ⟨10157,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10157,by decide⟩ = (⟨30991721239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10157,by decide⟩ = (⟨143481761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10157_0_0j0
  · exact n10157_0_0j1
  · exact n10157_0_0j2
  · exact n10157_0_0j3
  · exact n10157_0_0j4
  · exact n10157_0_0j5
  · exact n10157_0_0j6
  · exact n10157_0_0j7
  · exact n10157_0_0j8
  · exact n10157_0_0j9
  · exact n10157_0_0j10
private theorem n10158_0_0j0 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t0
private theorem n10158_0_0j1 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t1
private theorem n10158_0_0j2 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t2
private theorem n10158_0_0j3 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t3
private theorem n10158_0_0j5 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t5
private theorem n10158_0_0j6 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10158_0_0v (fun _ => activeSpan136) n10158_0_0t6
private theorem n10158_0_0j7 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t7
private theorem n10158_0_0j8 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t8
private theorem n10158_0_0j9 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10158_0_0v (by simp) n10158_0_0t9
private theorem n10158_0_0j4 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10158_valid endpointValue10159_valid endpointPass10158_4
private theorem n10158_0_0j10 : SpanFeatureComponent (atomOwner ⟨10158,by decide⟩) 136 (⟨143481761,209715200,by decide,by decide⟩ : ℚ) (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10158_valid endpointValue10159_valid endpointPass10158_10
theorem atomReplay10158 : Numerics.SpanFeatureBounds (atomOwner ⟨10158,by decide⟩) (atomSpan ⟨10158,by decide⟩) (atomLeft ⟨10158,by decide⟩) (atomRight ⟨10158,by decide⟩) := by
  have hs : atomSpan ⟨10158,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10158,by decide⟩ = (⟨143481761,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10158,by decide⟩ = (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10158_0_0j0
  · exact n10158_0_0j1
  · exact n10158_0_0j2
  · exact n10158_0_0j3
  · exact n10158_0_0j4
  · exact n10158_0_0j5
  · exact n10158_0_0j6
  · exact n10158_0_0j7
  · exact n10158_0_0j8
  · exact n10158_0_0j9
  · exact n10158_0_0j10
private theorem n10159_0_0j0 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t0
private theorem n10159_0_0j1 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t1
private theorem n10159_0_0j2 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t2
private theorem n10159_0_0j3 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t3
private theorem n10159_0_0j5 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t5
private theorem n10159_0_0j6 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10159_0_0v (fun _ => activeSpan136) n10159_0_0t6
private theorem n10159_0_0j7 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t7
private theorem n10159_0_0j8 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t8
private theorem n10159_0_0j9 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10159_0_0v (by simp) n10159_0_0t9
private theorem n10159_0_0j4 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10159_valid endpointValue10160_valid endpointPass10159_4
private theorem n10159_0_0j10 : SpanFeatureComponent (atomOwner ⟨10159,by decide⟩) 136 (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) (⟨484261489,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10159_valid endpointValue10160_valid endpointPass10159_10
theorem atomReplay10159 : Numerics.SpanFeatureBounds (atomOwner ⟨10159,by decide⟩) (atomSpan ⟨10159,by decide⟩) (atomLeft ⟨10159,by decide⟩) (atomRight ⟨10159,by decide⟩) := by
  have hs : atomSpan ⟨10159,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10159,by decide⟩ = (⟨30992398397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10159,by decide⟩ = (⟨484261489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10159_0_0j0
  · exact n10159_0_0j1
  · exact n10159_0_0j2
  · exact n10159_0_0j3
  · exact n10159_0_0j4
  · exact n10159_0_0j5
  · exact n10159_0_0j6
  · exact n10159_0_0j7
  · exact n10159_0_0j8
  · exact n10159_0_0j9
  · exact n10159_0_0j10
private theorem n10160_0_0j0 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t0
private theorem n10160_0_0j1 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t1
private theorem n10160_0_0j2 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t2
private theorem n10160_0_0j3 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t3
private theorem n10160_0_0j5 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t5
private theorem n10160_0_0j6 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10160_0_0v (fun _ => activeSpan136) n10160_0_0t6
private theorem n10160_0_0j7 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t7
private theorem n10160_0_0j8 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t8
private theorem n10160_0_0j9 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10160_0_0v (by simp) n10160_0_0t9
private theorem n10160_0_0j4 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10160_valid endpointValue10161_valid endpointPass10160_4
private theorem n10160_0_0j10 : SpanFeatureComponent (atomOwner ⟨10160,by decide⟩) 136 (⟨484261489,707788800,by decide,by decide⟩ : ℚ) (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10160_valid endpointValue10161_valid endpointPass10160_10
theorem atomReplay10160 : Numerics.SpanFeatureBounds (atomOwner ⟨10160,by decide⟩) (atomSpan ⟨10160,by decide⟩) (atomLeft ⟨10160,by decide⟩) (atomRight ⟨10160,by decide⟩) := by
  have hs : atomSpan ⟨10160,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10160,by decide⟩ = (⟨484261489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10160,by decide⟩ = (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10160_0_0j0
  · exact n10160_0_0j1
  · exact n10160_0_0j2
  · exact n10160_0_0j3
  · exact n10160_0_0j4
  · exact n10160_0_0j5
  · exact n10160_0_0j6
  · exact n10160_0_0j7
  · exact n10160_0_0j8
  · exact n10160_0_0j9
  · exact n10160_0_0j10
private theorem n10161_0_0j0 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t0
private theorem n10161_0_0j1 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t1
private theorem n10161_0_0j2 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t2
private theorem n10161_0_0j3 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t3
private theorem n10161_0_0j5 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t5
private theorem n10161_0_0j6 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10161_0_0v (fun _ => activeSpan136) n10161_0_0t6
private theorem n10161_0_0j7 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t7
private theorem n10161_0_0j8 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t8
private theorem n10161_0_0j9 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10161_0_0v (by simp) n10161_0_0t9
private theorem n10161_0_0j4 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10161_valid endpointValue10162_valid endpointPass10161_4
private theorem n10161_0_0j10 : SpanFeatureComponent (atomOwner ⟨10161,by decide⟩) 136 (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10161_valid endpointValue10162_valid endpointPass10161_10
theorem atomReplay10161 : Numerics.SpanFeatureBounds (atomOwner ⟨10161,by decide⟩) (atomSpan ⟨10161,by decide⟩) (atomLeft ⟨10161,by decide⟩) (atomRight ⟨10161,by decide⟩) := by
  have hs : atomSpan ⟨10161,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10161,by decide⟩ = (⟨1147891521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10161,by decide⟩ = (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10161_0_0j0
  · exact n10161_0_0j1
  · exact n10161_0_0j2
  · exact n10161_0_0j3
  · exact n10161_0_0j4
  · exact n10161_0_0j5
  · exact n10161_0_0j6
  · exact n10161_0_0j7
  · exact n10161_0_0j8
  · exact n10161_0_0j9
  · exact n10161_0_0j10
private theorem n10162_0_0j0 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t0
private theorem n10162_0_0j1 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t1
private theorem n10162_0_0j2 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t2
private theorem n10162_0_0j3 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t3
private theorem n10162_0_0j5 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t5
private theorem n10162_0_0j6 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10162_0_0v (fun _ => activeSpan136) n10162_0_0t6
private theorem n10162_0_0j7 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t7
private theorem n10162_0_0j8 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t8
private theorem n10162_0_0j9 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10162_0_0v (by simp) n10162_0_0t9
private theorem n10162_0_0j4 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10162_valid endpointValue10163_valid endpointPass10162_4
private theorem n10162_0_0j10 : SpanFeatureComponent (atomOwner ⟨10162,by decide⟩) 136 (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10162_valid endpointValue10163_valid endpointPass10162_10
theorem atomReplay10162 : Numerics.SpanFeatureBounds (atomOwner ⟨10162,by decide⟩) (atomSpan ⟨10162,by decide⟩) (atomLeft ⟨10162,by decide⟩) (atomRight ⟨10162,by decide⟩) := by
  have hs : atomSpan ⟨10162,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10162,by decide⟩ = (⟨3874175713,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10162,by decide⟩ = (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10162_0_0j0
  · exact n10162_0_0j1
  · exact n10162_0_0j2
  · exact n10162_0_0j3
  · exact n10162_0_0j4
  · exact n10162_0_0j5
  · exact n10162_0_0j6
  · exact n10162_0_0j7
  · exact n10162_0_0j8
  · exact n10162_0_0j9
  · exact n10162_0_0j10
private theorem n10163_0_0j0 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t0
private theorem n10163_0_0j1 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t1
private theorem n10163_0_0j2 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t2
private theorem n10163_0_0j3 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t3
private theorem n10163_0_0j5 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t5
private theorem n10163_0_0j6 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10163_0_0v (fun _ => activeSpan136) n10163_0_0t6
private theorem n10163_0_0j7 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t7
private theorem n10163_0_0j8 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t8
private theorem n10163_0_0j9 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10163_0_0v (by simp) n10163_0_0t9
private theorem n10163_0_0j4 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10163_valid endpointValue10164_valid endpointPass10163_4
private theorem n10163_0_0j10 : SpanFeatureComponent (atomOwner ⟨10163,by decide⟩) 136 (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) (⟨4379,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10163_valid endpointValue10164_valid endpointPass10163_10
theorem atomReplay10163 : Numerics.SpanFeatureBounds (atomOwner ⟨10163,by decide⟩) (atomSpan ⟨10163,by decide⟩) (atomLeft ⟨10163,by decide⟩) (atomRight ⟨10163,by decide⟩) := by
  have hs : atomSpan ⟨10163,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10163,by decide⟩ = (⟨30993739201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10163,by decide⟩ = (⟨4379,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10163_0_0j0
  · exact n10163_0_0j1
  · exact n10163_0_0j2
  · exact n10163_0_0j3
  · exact n10163_0_0j4
  · exact n10163_0_0j5
  · exact n10163_0_0j6
  · exact n10163_0_0j7
  · exact n10163_0_0j8
  · exact n10163_0_0j9
  · exact n10163_0_0j10
private theorem n10164_0_0j0 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t0
private theorem n10164_0_0j1 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t1
private theorem n10164_0_0j2 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t2
private theorem n10164_0_0j3 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t3
private theorem n10164_0_0j5 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t5
private theorem n10164_0_0j6 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10164_0_0v (fun _ => activeSpan136) n10164_0_0t6
private theorem n10164_0_0j7 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t7
private theorem n10164_0_0j8 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t8
private theorem n10164_0_0j9 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10164_0_0v (by simp) n10164_0_0t9
private theorem n10164_0_0j4 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10164_valid endpointValue10165_valid endpointPass10164_4
private theorem n10164_0_0j10 : SpanFeatureComponent (atomOwner ⟨10164,by decide⟩) 136 (⟨4379,6400,by decide,by decide⟩ : ℚ) (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10164_valid endpointValue10165_valid endpointPass10164_10
theorem atomReplay10164 : Numerics.SpanFeatureBounds (atomOwner ⟨10164,by decide⟩) (atomSpan ⟨10164,by decide⟩) (atomLeft ⟨10164,by decide⟩) (atomRight ⟨10164,by decide⟩) := by
  have hs : atomSpan ⟨10164,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10164,by decide⟩ = (⟨4379,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10164,by decide⟩ = (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10164_0_0j0
  · exact n10164_0_0j1
  · exact n10164_0_0j2
  · exact n10164_0_0j3
  · exact n10164_0_0j4
  · exact n10164_0_0j5
  · exact n10164_0_0j6
  · exact n10164_0_0j7
  · exact n10164_0_0j8
  · exact n10164_0_0j9
  · exact n10164_0_0j10
private theorem n10165_0_0j0 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t0
private theorem n10165_0_0j1 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t1
private theorem n10165_0_0j2 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t2
private theorem n10165_0_0j3 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t3
private theorem n10165_0_0j5 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t5
private theorem n10165_0_0j6 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10165_0_0v (fun _ => activeSpan136) n10165_0_0t6
private theorem n10165_0_0j7 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t7
private theorem n10165_0_0j8 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t8
private theorem n10165_0_0j9 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10165_0_0v (by simp) n10165_0_0t9
private theorem n10165_0_0j4 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10165_valid endpointValue10166_valid endpointPass10165_4
private theorem n10165_0_0j10 : SpanFeatureComponent (atomOwner ⟨10165,by decide⟩) 136 (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10165_valid endpointValue10166_valid endpointPass10165_10
theorem atomReplay10165 : Numerics.SpanFeatureBounds (atomOwner ⟨10165,by decide⟩) (atomSpan ⟨10165,by decide⟩) (atomLeft ⟨10165,by decide⟩) (atomRight ⟨10165,by decide⟩) := by
  have hs : atomSpan ⟨10165,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10165,by decide⟩ = (⟨30994402751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10165,by decide⟩ = (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10165_0_0j0
  · exact n10165_0_0j1
  · exact n10165_0_0j2
  · exact n10165_0_0j3
  · exact n10165_0_0j4
  · exact n10165_0_0j5
  · exact n10165_0_0j6
  · exact n10165_0_0j7
  · exact n10165_0_0j8
  · exact n10165_0_0j9
  · exact n10165_0_0j10
private theorem n10166_0_0j0 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t0
private theorem n10166_0_0j1 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t1
private theorem n10166_0_0j2 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t2
private theorem n10166_0_0j3 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t3
private theorem n10166_0_0j5 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t5
private theorem n10166_0_0j6 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10166_0_0v (fun _ => activeSpan136) n10166_0_0t6
private theorem n10166_0_0j7 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t7
private theorem n10166_0_0j8 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t8
private theorem n10166_0_0j9 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10166_0_0v (by simp) n10166_0_0t9
private theorem n10166_0_0j4 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10166_valid endpointValue10167_valid endpointPass10166_4
private theorem n10166_0_0j10 : SpanFeatureComponent (atomOwner ⟨10166,by decide⟩) 136 (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10166_valid endpointValue10167_valid endpointPass10166_10
theorem atomReplay10166 : Numerics.SpanFeatureBounds (atomOwner ⟨10166,by decide⟩) (atomSpan ⟨10166,by decide⟩) (atomLeft ⟨10166,by decide⟩) (atomRight ⟨10166,by decide⟩) := by
  have hs : atomSpan ⟨10166,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10166,by decide⟩ = (⟨3874341599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10166,by decide⟩ = (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10166_0_0j0
  · exact n10166_0_0j1
  · exact n10166_0_0j2
  · exact n10166_0_0j3
  · exact n10166_0_0j4
  · exact n10166_0_0j5
  · exact n10166_0_0j6
  · exact n10166_0_0j7
  · exact n10166_0_0j8
  · exact n10166_0_0j9
  · exact n10166_0_0j10
private theorem n10167_0_0j0 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t0
private theorem n10167_0_0j1 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t1
private theorem n10167_0_0j2 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t2
private theorem n10167_0_0j3 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t3
private theorem n10167_0_0j5 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t5
private theorem n10167_0_0j6 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10167_0_0v (fun _ => activeSpan136) n10167_0_0t6
private theorem n10167_0_0j7 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t7
private theorem n10167_0_0j8 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t8
private theorem n10167_0_0j9 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10167_0_0v (by simp) n10167_0_0t9
private theorem n10167_0_0j4 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10167_valid endpointValue10168_valid endpointPass10167_4
private theorem n10167_0_0j10 : SpanFeatureComponent (atomOwner ⟨10167,by decide⟩) 136 (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) (⟨484302959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10167_valid endpointValue10168_valid endpointPass10167_10
theorem atomReplay10167 : Numerics.SpanFeatureBounds (atomOwner ⟨10167,by decide⟩) (atomSpan ⟨10167,by decide⟩) (atomLeft ⟨10167,by decide⟩) (atomRight ⟨10167,by decide⟩) := by
  have hs : atomSpan ⟨10167,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10167,by decide⟩ = (⟨1147965247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10167,by decide⟩ = (⟨484302959,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10167_0_0j0
  · exact n10167_0_0j1
  · exact n10167_0_0j2
  · exact n10167_0_0j3
  · exact n10167_0_0j4
  · exact n10167_0_0j5
  · exact n10167_0_0j6
  · exact n10167_0_0j7
  · exact n10167_0_0j8
  · exact n10167_0_0j9
  · exact n10167_0_0j10
private theorem n10168_0_0j0 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t0
private theorem n10168_0_0j1 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t1
private theorem n10168_0_0j2 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t2
private theorem n10168_0_0j3 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t3
private theorem n10168_0_0j5 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t5
private theorem n10168_0_0j6 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10168_0_0v (fun _ => activeSpan136) n10168_0_0t6
private theorem n10168_0_0j7 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t7
private theorem n10168_0_0j8 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t8
private theorem n10168_0_0j9 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10168_0_0v (by simp) n10168_0_0t9
private theorem n10168_0_0j4 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10168_valid endpointValue10169_valid endpointPass10168_4
private theorem n10168_0_0j10 : SpanFeatureComponent (atomOwner ⟨10168,by decide⟩) 136 (⟨484302959,707788800,by decide,by decide⟩ : ℚ) (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10168_valid endpointValue10169_valid endpointPass10168_10
theorem atomReplay10168 : Numerics.SpanFeatureBounds (atomOwner ⟨10168,by decide⟩) (atomSpan ⟨10168,by decide⟩) (atomLeft ⟨10168,by decide⟩) (atomRight ⟨10168,by decide⟩) := by
  have hs : atomSpan ⟨10168,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10168,by decide⟩ = (⟨484302959,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10168,by decide⟩ = (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10168_0_0j0
  · exact n10168_0_0j1
  · exact n10168_0_0j2
  · exact n10168_0_0j3
  · exact n10168_0_0j4
  · exact n10168_0_0j5
  · exact n10168_0_0j6
  · exact n10168_0_0j7
  · exact n10168_0_0j8
  · exact n10168_0_0j9
  · exact n10168_0_0j10
private theorem n10169_0_0j0 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t0
private theorem n10169_0_0j1 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t1
private theorem n10169_0_0j2 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t2
private theorem n10169_0_0j3 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t3
private theorem n10169_0_0j5 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t5
private theorem n10169_0_0j6 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10169_0_0v (fun _ => activeSpan136) n10169_0_0t6
private theorem n10169_0_0j7 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t7
private theorem n10169_0_0j8 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t8
private theorem n10169_0_0j9 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10169_0_0v (by simp) n10169_0_0t9
private theorem n10169_0_0j4 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10169_valid endpointValue10170_valid endpointPass10169_4
private theorem n10169_0_0j10 : SpanFeatureComponent (atomOwner ⟨10169,by decide⟩) 136 (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) (⟨143500191,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10169_valid endpointValue10170_valid endpointPass10169_10
theorem atomReplay10169 : Numerics.SpanFeatureBounds (atomOwner ⟨10169,by decide⟩) (atomSpan ⟨10169,by decide⟩) (atomLeft ⟨10169,by decide⟩) (atomRight ⟨10169,by decide⟩) := by
  have hs : atomSpan ⟨10169,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10169,by decide⟩ = (⟨30995715907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10169,by decide⟩ = (⟨143500191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10169_0_0j0
  · exact n10169_0_0j1
  · exact n10169_0_0j2
  · exact n10169_0_0j3
  · exact n10169_0_0j4
  · exact n10169_0_0j5
  · exact n10169_0_0j6
  · exact n10169_0_0j7
  · exact n10169_0_0j8
  · exact n10169_0_0j9
  · exact n10169_0_0j10
private theorem n10170_0_0j0 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t0
private theorem n10170_0_0j1 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t1
private theorem n10170_0_0j2 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t2
private theorem n10170_0_0j3 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t3
private theorem n10170_0_0j5 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t5
private theorem n10170_0_0j6 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10170_0_0v (fun _ => activeSpan136) n10170_0_0t6
private theorem n10170_0_0j7 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t7
private theorem n10170_0_0j8 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t8
private theorem n10170_0_0j9 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10170_0_0v (by simp) n10170_0_0t9
private theorem n10170_0_0j4 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10170_valid endpointValue10171_valid endpointPass10170_4
private theorem n10170_0_0j10 : SpanFeatureComponent (atomOwner ⟨10170,by decide⟩) 136 (⟨143500191,209715200,by decide,by decide⟩ : ℚ) (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10170_valid endpointValue10171_valid endpointPass10170_10
theorem atomReplay10170 : Numerics.SpanFeatureBounds (atomOwner ⟨10170,by decide⟩) (atomSpan ⟨10170,by decide⟩) (atomLeft ⟨10170,by decide⟩) (atomRight ⟨10170,by decide⟩) := by
  have hs : atomSpan ⟨10170,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10170,by decide⟩ = (⟨143500191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10170,by decide⟩ = (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10170_0_0j0
  · exact n10170_0_0j1
  · exact n10170_0_0j2
  · exact n10170_0_0j3
  · exact n10170_0_0j4
  · exact n10170_0_0j5
  · exact n10170_0_0j6
  · exact n10170_0_0j7
  · exact n10170_0_0j8
  · exact n10170_0_0j9
  · exact n10170_0_0j10
private theorem n10171_0_0j0 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t0
private theorem n10171_0_0j1 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t1
private theorem n10171_0_0j2 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t2
private theorem n10171_0_0j3 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t3
private theorem n10171_0_0j5 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t5
private theorem n10171_0_0j6 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10171_0_0v (fun _ => activeSpan136) n10171_0_0t6
private theorem n10171_0_0j7 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t7
private theorem n10171_0_0j8 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t8
private theorem n10171_0_0j9 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10171_0_0v (by simp) n10171_0_0t9
private theorem n10171_0_0j4 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10171_valid endpointValue10172_valid endpointPass10171_4
private theorem n10171_0_0j10 : SpanFeatureComponent (atomOwner ⟨10171,by decide⟩) 136 (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) (⟨60540407,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10171_valid endpointValue10172_valid endpointPass10171_10
theorem atomReplay10171 : Numerics.SpanFeatureBounds (atomOwner ⟨10171,by decide⟩) (atomSpan ⟨10171,by decide⟩) (atomLeft ⟨10171,by decide⟩) (atomRight ⟨10171,by decide⟩) := by
  have hs : atomSpan ⟨10171,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10171,by decide⟩ = (⟨30996365417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10171,by decide⟩ = (⟨60540407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10171_0_0j0
  · exact n10171_0_0j1
  · exact n10171_0_0j2
  · exact n10171_0_0j3
  · exact n10171_0_0j4
  · exact n10171_0_0j5
  · exact n10171_0_0j6
  · exact n10171_0_0j7
  · exact n10171_0_0j8
  · exact n10171_0_0j9
  · exact n10171_0_0j10
private theorem n10172_0_0j0 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t0
private theorem n10172_0_0j1 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t1
private theorem n10172_0_0j2 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t2
private theorem n10172_0_0j3 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t3
private theorem n10172_0_0j5 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t5
private theorem n10172_0_0j6 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10172_0_0v (fun _ => activeSpan136) n10172_0_0t6
private theorem n10172_0_0j7 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t7
private theorem n10172_0_0j8 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t8
private theorem n10172_0_0j9 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10172_0_0v (by simp) n10172_0_0t9
private theorem n10172_0_0j4 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10172_valid endpointValue10173_valid endpointPass10172_4
private theorem n10172_0_0j10 : SpanFeatureComponent (atomOwner ⟨10172,by decide⟩) 136 (⟨60540407,88473600,by decide,by decide⟩ : ℚ) (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10172_valid endpointValue10173_valid endpointPass10172_10
theorem atomReplay10172 : Numerics.SpanFeatureBounds (atomOwner ⟨10172,by decide⟩) (atomSpan ⟨10172,by decide⟩) (atomLeft ⟨10172,by decide⟩) (atomRight ⟨10172,by decide⟩) := by
  have hs : atomSpan ⟨10172,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10172,by decide⟩ = (⟨60540407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10172,by decide⟩ = (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10172_0_0j0
  · exact n10172_0_0j1
  · exact n10172_0_0j2
  · exact n10172_0_0j3
  · exact n10172_0_0j4
  · exact n10172_0_0j5
  · exact n10172_0_0j6
  · exact n10172_0_0j7
  · exact n10172_0_0j8
  · exact n10172_0_0j9
  · exact n10172_0_0j10
private theorem n10173_0_0j0 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t0
private theorem n10173_0_0j1 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t1
private theorem n10173_0_0j2 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t2
private theorem n10173_0_0j3 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t3
private theorem n10173_0_0j5 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t5
private theorem n10173_0_0j6 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10173_0_0v (fun _ => activeSpan136) n10173_0_0t6
private theorem n10173_0_0j7 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t7
private theorem n10173_0_0j8 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t8
private theorem n10173_0_0j9 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10173_0_0v (by simp) n10173_0_0t9
private theorem n10173_0_0j4 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10173_valid endpointValue10174_valid endpointPass10173_4
private theorem n10173_0_0j10 : SpanFeatureComponent (atomOwner ⟨10173,by decide⟩) 136 (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10173_valid endpointValue10174_valid endpointPass10173_10
theorem atomReplay10173 : Numerics.SpanFeatureBounds (atomOwner ⟨10173,by decide⟩) (atomSpan ⟨10173,by decide⟩) (atomLeft ⟨10173,by decide⟩) (atomRight ⟨10173,by decide⟩) := by
  have hs : atomSpan ⟨10173,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10173,by decide⟩ = (⟨1148037413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10173,by decide⟩ = (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10173_0_0j0
  · exact n10173_0_0j1
  · exact n10173_0_0j2
  · exact n10173_0_0j3
  · exact n10173_0_0j4
  · exact n10173_0_0j5
  · exact n10173_0_0j6
  · exact n10173_0_0j7
  · exact n10173_0_0j8
  · exact n10173_0_0j9
  · exact n10173_0_0j10
private theorem n10174_0_0j0 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t0
private theorem n10174_0_0j1 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t1
private theorem n10174_0_0j2 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t2
private theorem n10174_0_0j3 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t3
private theorem n10174_0_0j5 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t5
private theorem n10174_0_0j6 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10174_0_0v (fun _ => activeSpan136) n10174_0_0t6
private theorem n10174_0_0j7 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t7
private theorem n10174_0_0j8 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t8
private theorem n10174_0_0j9 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10174_0_0v (by simp) n10174_0_0t9
private theorem n10174_0_0j4 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10174_valid endpointValue10175_valid endpointPass10174_4
private theorem n10174_0_0j10 : SpanFeatureComponent (atomOwner ⟨10174,by decide⟩) 136 (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10174_valid endpointValue10175_valid endpointPass10174_10
theorem atomReplay10174 : Numerics.SpanFeatureBounds (atomOwner ⟨10174,by decide⟩) (atomSpan ⟨10174,by decide⟩) (atomLeft ⟨10174,by decide⟩) (atomRight ⟨10174,by decide⟩) := by
  have hs : atomSpan ⟨10174,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10174,by decide⟩ = (⟨3874666339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10174,by decide⟩ = (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10174_0_0j0
  · exact n10174_0_0j1
  · exact n10174_0_0j2
  · exact n10174_0_0j3
  · exact n10174_0_0j4
  · exact n10174_0_0j5
  · exact n10174_0_0j6
  · exact n10174_0_0j7
  · exact n10174_0_0j8
  · exact n10174_0_0j9
  · exact n10174_0_0j10
private theorem n10175_0_0j0 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t0
private theorem n10175_0_0j1 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t1
private theorem n10175_0_0j2 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t2
private theorem n10175_0_0j3 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t3
private theorem n10175_0_0j5 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t5
private theorem n10175_0_0j6 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10175_0_0v (fun _ => activeSpan136) n10175_0_0t6
private theorem n10175_0_0j7 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t7
private theorem n10175_0_0j8 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t8
private theorem n10175_0_0j9 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10175_0_0v (by simp) n10175_0_0t9
private theorem n10175_0_0j4 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10175_valid endpointValue10176_valid endpointPass10175_4
private theorem n10175_0_0j10 : SpanFeatureComponent (atomOwner ⟨10175,by decide⟩) 136 (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) (⟨17938639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10175_valid endpointValue10176_valid endpointPass10175_10
theorem atomReplay10175 : Numerics.SpanFeatureBounds (atomOwner ⟨10175,by decide⟩) (atomSpan ⟨10175,by decide⟩) (atomLeft ⟨10175,by decide⟩) (atomRight ⟨10175,by decide⟩) := by
  have hs : atomSpan ⟨10175,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10175,by decide⟩ = (⟨30997650061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10175,by decide⟩ = (⟨17938639,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10175_0_0j0
  · exact n10175_0_0j1
  · exact n10175_0_0j2
  · exact n10175_0_0j3
  · exact n10175_0_0j4
  · exact n10175_0_0j5
  · exact n10175_0_0j6
  · exact n10175_0_0j7
  · exact n10175_0_0j8
  · exact n10175_0_0j9
  · exact n10175_0_0j10

theorem replayPart317 : CoversIndices AtomReplayed 10144 10176 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10144 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10144
  · intro h
    exact atomReplay10145
  · intro h
    exact atomReplay10146
  · intro h
    exact atomReplay10147
  · intro h
    exact atomReplay10148
  · intro h
    exact atomReplay10149
  · intro h
    exact atomReplay10150
  · intro h
    exact atomReplay10151
  · intro h
    exact atomReplay10152
  · intro h
    exact atomReplay10153
  · intro h
    exact atomReplay10154
  · intro h
    exact atomReplay10155
  · intro h
    exact atomReplay10156
  · intro h
    exact atomReplay10157
  · intro h
    exact atomReplay10158
  · intro h
    exact atomReplay10159
  · intro h
    exact atomReplay10160
  · intro h
    exact atomReplay10161
  · intro h
    exact atomReplay10162
  · intro h
    exact atomReplay10163
  · intro h
    exact atomReplay10164
  · intro h
    exact atomReplay10165
  · intro h
    exact atomReplay10166
  · intro h
    exact atomReplay10167
  · intro h
    exact atomReplay10168
  · intro h
    exact atomReplay10169
  · intro h
    exact atomReplay10170
  · intro h
    exact atomReplay10171
  · intro h
    exact atomReplay10172
  · intro h
    exact atomReplay10173
  · intro h
    exact atomReplay10174
  · intro h
    exact atomReplay10175
end Frankl.CertificateFeature
