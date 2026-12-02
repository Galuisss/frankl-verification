import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part346
import Frankl.CertificateFeatureReplay.Part344
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11072_0_0j0 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t0
private theorem n11072_0_0j1 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t1
private theorem n11072_0_0j2 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t2
private theorem n11072_0_0j3 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t3
private theorem n11072_0_0j5 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t5
private theorem n11072_0_0j6 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11072_0_0v (fun _ => activeSpan138) n11072_0_0t6
private theorem n11072_0_0j7 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t7
private theorem n11072_0_0j8 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t8
private theorem n11072_0_0j9 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11072_0_0v (by simp) n11072_0_0t9
private theorem n11072_0_0j4 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11072_valid endpointValue11073_valid endpointPass11072_4
private theorem n11072_0_0j10 : SpanFeatureComponent (atomOwner ⟨11072,by decide⟩) 138 (⟨119771,172800,by decide,by decide⟩ : ℚ) (⟨145361613,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11072_valid endpointValue11073_valid endpointPass11072_10
theorem atomReplay11072 : Numerics.SpanFeatureBounds (atomOwner ⟨11072,by decide⟩) (atomSpan ⟨11072,by decide⟩) (atomLeft ⟨11072,by decide⟩) (atomRight ⟨11072,by decide⟩) := by
  have hs : atomSpan ⟨11072,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11072,by decide⟩ = (⟨119771,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11072,by decide⟩ = (⟨145361613,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11072_0_0j0
  · exact n11072_0_0j1
  · exact n11072_0_0j2
  · exact n11072_0_0j3
  · exact n11072_0_0j4
  · exact n11072_0_0j5
  · exact n11072_0_0j6
  · exact n11072_0_0j7
  · exact n11072_0_0j8
  · exact n11072_0_0j9
  · exact n11072_0_0j10
private theorem n11073_0_0j0 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t0
private theorem n11073_0_0j1 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t1
private theorem n11073_0_0j2 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t2
private theorem n11073_0_0j3 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t3
private theorem n11073_0_0j5 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t5
private theorem n11073_0_0j6 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11073_0_0v (fun _ => activeSpan138) n11073_0_0t6
private theorem n11073_0_0j7 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t7
private theorem n11073_0_0j8 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t8
private theorem n11073_0_0j9 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11073_0_0v (by simp) n11073_0_0t9
private theorem n11073_0_0j4 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11073_valid endpointValue11074_valid endpointPass11073_4
private theorem n11073_0_0j10 : SpanFeatureComponent (atomOwner ⟨11073,by decide⟩) 138 (⟨145361613,209715200,by decide,by decide⟩ : ℚ) (⟨490608847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11073_valid endpointValue11074_valid endpointPass11073_10
theorem atomReplay11073 : Numerics.SpanFeatureBounds (atomOwner ⟨11073,by decide⟩) (atomSpan ⟨11073,by decide⟩) (atomLeft ⟨11073,by decide⟩) (atomRight ⟨11073,by decide⟩) := by
  have hs : atomSpan ⟨11073,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11073,by decide⟩ = (⟨145361613,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11073,by decide⟩ = (⟨490608847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11073_0_0j0
  · exact n11073_0_0j1
  · exact n11073_0_0j2
  · exact n11073_0_0j3
  · exact n11073_0_0j4
  · exact n11073_0_0j5
  · exact n11073_0_0j6
  · exact n11073_0_0j7
  · exact n11073_0_0j8
  · exact n11073_0_0j9
  · exact n11073_0_0j10
private theorem n11074_0_0j0 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t0
private theorem n11074_0_0j1 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t1
private theorem n11074_0_0j2 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t2
private theorem n11074_0_0j3 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t3
private theorem n11074_0_0j5 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t5
private theorem n11074_0_0j6 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11074_0_0v (fun _ => activeSpan138) n11074_0_0t6
private theorem n11074_0_0j7 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t7
private theorem n11074_0_0j8 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t8
private theorem n11074_0_0j9 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11074_0_0v (by simp) n11074_0_0t9
private theorem n11074_0_0j4 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11074_valid endpointValue11075_valid endpointPass11074_4
private theorem n11074_0_0j10 : SpanFeatureComponent (atomOwner ⟨11074,by decide⟩) 138 (⟨490608847,707788800,by decide,by decide⟩ : ℚ) (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11074_valid endpointValue11075_valid endpointPass11074_10
theorem atomReplay11074 : Numerics.SpanFeatureBounds (atomOwner ⟨11074,by decide⟩) (atomSpan ⟨11074,by decide⟩) (atomLeft ⟨11074,by decide⟩) (atomRight ⟨11074,by decide⟩) := by
  have hs : atomSpan ⟨11074,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11074,by decide⟩ = (⟨490608847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11074,by decide⟩ = (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11074_0_0j0
  · exact n11074_0_0j1
  · exact n11074_0_0j2
  · exact n11074_0_0j3
  · exact n11074_0_0j4
  · exact n11074_0_0j5
  · exact n11074_0_0j6
  · exact n11074_0_0j7
  · exact n11074_0_0j8
  · exact n11074_0_0j9
  · exact n11074_0_0j10
private theorem n11075_0_0j0 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t0
private theorem n11075_0_0j1 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t1
private theorem n11075_0_0j2 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t2
private theorem n11075_0_0j3 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t3
private theorem n11075_0_0j5 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t5
private theorem n11075_0_0j6 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11075_0_0v (fun _ => activeSpan138) n11075_0_0t6
private theorem n11075_0_0j7 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t7
private theorem n11075_0_0j8 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t8
private theorem n11075_0_0j9 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11075_0_0v (by simp) n11075_0_0t9
private theorem n11075_0_0j4 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11075_valid endpointValue11076_valid endpointPass11075_4
private theorem n11075_0_0j10 : SpanFeatureComponent (atomOwner ⟨11075,by decide⟩) 138 (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) (⟨2271461,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11075_valid endpointValue11076_valid endpointPass11075_10
theorem atomReplay11075 : Numerics.SpanFeatureBounds (atomOwner ⟨11075,by decide⟩) (atomSpan ⟨11075,by decide⟩) (atomLeft ⟨11075,by decide⟩) (atomRight ⟨11075,by decide⟩) := by
  have hs : atomSpan ⟨11075,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11075,by decide⟩ = (⟨3924977797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11075,by decide⟩ = (⟨2271461,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11075_0_0j0
  · exact n11075_0_0j1
  · exact n11075_0_0j2
  · exact n11075_0_0j3
  · exact n11075_0_0j4
  · exact n11075_0_0j5
  · exact n11075_0_0j6
  · exact n11075_0_0j7
  · exact n11075_0_0j8
  · exact n11075_0_0j9
  · exact n11075_0_0j10
private theorem n11076_0_0j0 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t0
private theorem n11076_0_0j1 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t1
private theorem n11076_0_0j2 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t2
private theorem n11076_0_0j3 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t3
private theorem n11076_0_0j5 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t5
private theorem n11076_0_0j6 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11076_0_0v (fun _ => activeSpan138) n11076_0_0t6
private theorem n11076_0_0j7 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t7
private theorem n11076_0_0j8 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t8
private theorem n11076_0_0j9 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11076_0_0v (by simp) n11076_0_0t9
private theorem n11076_0_0j4 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11076_valid endpointValue11077_valid endpointPass11076_4
private theorem n11076_0_0j10 : SpanFeatureComponent (atomOwner ⟨11076,by decide⟩) 138 (⟨2271461,3276800,by decide,by decide⟩ : ℚ) (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11076_valid endpointValue11077_valid endpointPass11076_10
theorem atomReplay11076 : Numerics.SpanFeatureBounds (atomOwner ⟨11076,by decide⟩) (atomSpan ⟨11076,by decide⟩) (atomLeft ⟨11076,by decide⟩) (atomRight ⟨11076,by decide⟩) := by
  have hs : atomSpan ⟨11076,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11076,by decide⟩ = (⟨2271461,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11076,by decide⟩ = (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11076_0_0j0
  · exact n11076_0_0j1
  · exact n11076_0_0j2
  · exact n11076_0_0j3
  · exact n11076_0_0j4
  · exact n11076_0_0j5
  · exact n11076_0_0j6
  · exact n11076_0_0j7
  · exact n11076_0_0j8
  · exact n11076_0_0j9
  · exact n11076_0_0j10
private theorem n11077_0_0j0 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t0
private theorem n11077_0_0j1 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t1
private theorem n11077_0_0j2 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t2
private theorem n11077_0_0j3 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t3
private theorem n11077_0_0j5 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t5
private theorem n11077_0_0j6 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11077_0_0v (fun _ => activeSpan138) n11077_0_0t6
private theorem n11077_0_0j7 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t7
private theorem n11077_0_0j8 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t8
private theorem n11077_0_0j9 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11077_0_0v (by simp) n11077_0_0t9
private theorem n11077_0_0j4 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11077_valid endpointValue11078_valid endpointPass11077_4
private theorem n11077_0_0j10 : SpanFeatureComponent (atomOwner ⟨11077,by decide⟩) 138 (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) (⟨490662197,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11077_valid endpointValue11078_valid endpointPass11077_10
theorem atomReplay11077 : Numerics.SpanFeatureBounds (atomOwner ⟨11077,by decide⟩) (atomSpan ⟨11077,by decide⟩) (atomLeft ⟨11077,by decide⟩) (atomRight ⟨11077,by decide⟩) := by
  have hs : atomSpan ⟨11077,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11077,by decide⟩ = (⟨3925191203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11077,by decide⟩ = (⟨490662197,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11077_0_0j0
  · exact n11077_0_0j1
  · exact n11077_0_0j2
  · exact n11077_0_0j3
  · exact n11077_0_0j4
  · exact n11077_0_0j5
  · exact n11077_0_0j6
  · exact n11077_0_0j7
  · exact n11077_0_0j8
  · exact n11077_0_0j9
  · exact n11077_0_0j10
private theorem n11078_0_0j0 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t0
private theorem n11078_0_0j1 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t1
private theorem n11078_0_0j2 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t2
private theorem n11078_0_0j3 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t3
private theorem n11078_0_0j5 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t5
private theorem n11078_0_0j6 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11078_0_0v (fun _ => activeSpan138) n11078_0_0t6
private theorem n11078_0_0j7 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t7
private theorem n11078_0_0j8 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t8
private theorem n11078_0_0j9 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11078_0_0v (by simp) n11078_0_0t9
private theorem n11078_0_0j4 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11078_valid endpointValue11079_valid endpointPass11078_4
private theorem n11078_0_0j10 : SpanFeatureComponent (atomOwner ⟨11078,by decide⟩) 138 (⟨490662197,707788800,by decide,by decide⟩ : ℚ) (⟨145385323,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11078_valid endpointValue11079_valid endpointPass11078_10
theorem atomReplay11078 : Numerics.SpanFeatureBounds (atomOwner ⟨11078,by decide⟩) (atomSpan ⟨11078,by decide⟩) (atomLeft ⟨11078,by decide⟩) (atomRight ⟨11078,by decide⟩) := by
  have hs : atomSpan ⟨11078,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11078,by decide⟩ = (⟨490662197,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11078,by decide⟩ = (⟨145385323,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11078_0_0j0
  · exact n11078_0_0j1
  · exact n11078_0_0j2
  · exact n11078_0_0j3
  · exact n11078_0_0j4
  · exact n11078_0_0j5
  · exact n11078_0_0j6
  · exact n11078_0_0j7
  · exact n11078_0_0j8
  · exact n11078_0_0j9
  · exact n11078_0_0j10
private theorem n11079_0_0j0 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t0
private theorem n11079_0_0j1 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t1
private theorem n11079_0_0j2 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t2
private theorem n11079_0_0j3 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t3
private theorem n11079_0_0j5 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t5
private theorem n11079_0_0j6 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11079_0_0v (fun _ => activeSpan138) n11079_0_0t6
private theorem n11079_0_0j7 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t7
private theorem n11079_0_0j8 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t8
private theorem n11079_0_0j9 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11079_0_0v (by simp) n11079_0_0t9
private theorem n11079_0_0j4 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11079_valid endpointValue11080_valid endpointPass11079_4
private theorem n11079_0_0j10 : SpanFeatureComponent (atomOwner ⟨11079,by decide⟩) 138 (⟨145385323,209715200,by decide,by decide⟩ : ℚ) (⟨7667011,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11079_valid endpointValue11080_valid endpointPass11079_10
theorem atomReplay11079 : Numerics.SpanFeatureBounds (atomOwner ⟨11079,by decide⟩) (atomSpan ⟨11079,by decide⟩) (atomLeft ⟨11079,by decide⟩) (atomRight ⟨11079,by decide⟩) := by
  have hs : atomSpan ⟨11079,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11079,by decide⟩ = (⟨145385323,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11079,by decide⟩ = (⟨7667011,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11079_0_0j0
  · exact n11079_0_0j1
  · exact n11079_0_0j2
  · exact n11079_0_0j3
  · exact n11079_0_0j4
  · exact n11079_0_0j5
  · exact n11079_0_0j6
  · exact n11079_0_0j7
  · exact n11079_0_0j8
  · exact n11079_0_0j9
  · exact n11079_0_0j10
private theorem n11080_0_0j0 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t0
private theorem n11080_0_0j1 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t1
private theorem n11080_0_0j2 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t2
private theorem n11080_0_0j3 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t3
private theorem n11080_0_0j5 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t5
private theorem n11080_0_0j6 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11080_0_0v (fun _ => activeSpan138) n11080_0_0t6
private theorem n11080_0_0j7 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t7
private theorem n11080_0_0j8 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t8
private theorem n11080_0_0j9 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11080_0_0v (by simp) n11080_0_0t9
private theorem n11080_0_0j4 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11080_valid endpointValue11081_valid endpointPass11080_4
private theorem n11080_0_0j10 : SpanFeatureComponent (atomOwner ⟨11080,by decide⟩) 138 (⟨7667011,11059200,by decide,by decide⟩ : ℚ) (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11080_valid endpointValue11081_valid endpointPass11080_10
theorem atomReplay11080 : Numerics.SpanFeatureBounds (atomOwner ⟨11080,by decide⟩) (atomSpan ⟨11080,by decide⟩) (atomLeft ⟨11080,by decide⟩) (atomRight ⟨11080,by decide⟩) := by
  have hs : atomSpan ⟨11080,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11080,by decide⟩ = (⟨7667011,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11080,by decide⟩ = (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11080_0_0j0
  · exact n11080_0_0j1
  · exact n11080_0_0j2
  · exact n11080_0_0j3
  · exact n11080_0_0j4
  · exact n11080_0_0j5
  · exact n11080_0_0j6
  · exact n11080_0_0j7
  · exact n11080_0_0j8
  · exact n11080_0_0j9
  · exact n11080_0_0j10
private theorem n11081_0_0j0 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t0
private theorem n11081_0_0j1 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t1
private theorem n11081_0_0j2 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t2
private theorem n11081_0_0j3 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t3
private theorem n11081_0_0j5 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t5
private theorem n11081_0_0j6 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11081_0_0v (fun _ => activeSpan138) n11081_0_0t6
private theorem n11081_0_0j7 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t7
private theorem n11081_0_0j8 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t8
private theorem n11081_0_0j9 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11081_0_0v (by simp) n11081_0_0t9
private theorem n11081_0_0j4 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11081_valid endpointValue11082_valid endpointPass11081_4
private theorem n11081_0_0j10 : SpanFeatureComponent (atomOwner ⟨11081,by decide⟩) 138 (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) (⟨18174633,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11081_valid endpointValue11082_valid endpointPass11081_10
theorem atomReplay11081 : Numerics.SpanFeatureBounds (atomOwner ⟨11081,by decide⟩) (atomSpan ⟨11081,by decide⟩) (atomLeft ⟨11081,by decide⟩) (atomRight ⟨11081,by decide⟩) := by
  have hs : atomSpan ⟨11081,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11081,by decide⟩ = (⟨3925615303,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11081,by decide⟩ = (⟨18174633,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11081_0_0j0
  · exact n11081_0_0j1
  · exact n11081_0_0j2
  · exact n11081_0_0j3
  · exact n11081_0_0j4
  · exact n11081_0_0j5
  · exact n11081_0_0j6
  · exact n11081_0_0j7
  · exact n11081_0_0j8
  · exact n11081_0_0j9
  · exact n11081_0_0j10
private theorem n11082_0_0j0 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t0
private theorem n11082_0_0j1 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t1
private theorem n11082_0_0j2 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t2
private theorem n11082_0_0j3 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t3
private theorem n11082_0_0j5 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t5
private theorem n11082_0_0j6 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11082_0_0v (fun _ => activeSpan138) n11082_0_0t6
private theorem n11082_0_0j7 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t7
private theorem n11082_0_0j8 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t8
private theorem n11082_0_0j9 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11082_0_0v (by simp) n11082_0_0t9
private theorem n11082_0_0j4 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11082_valid endpointValue11083_valid endpointPass11082_4
private theorem n11082_0_0j10 : SpanFeatureComponent (atomOwner ⟨11082,by decide⟩) 138 (⟨18174633,26214400,by decide,by decide⟩ : ℚ) (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11082_valid endpointValue11083_valid endpointPass11082_10
theorem atomReplay11082 : Numerics.SpanFeatureBounds (atomOwner ⟨11082,by decide⟩) (atomSpan ⟨11082,by decide⟩) (atomLeft ⟨11082,by decide⟩) (atomRight ⟨11082,by decide⟩) := by
  have hs : atomSpan ⟨11082,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11082,by decide⟩ = (⟨18174633,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11082,by decide⟩ = (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11082_0_0j0
  · exact n11082_0_0j1
  · exact n11082_0_0j2
  · exact n11082_0_0j3
  · exact n11082_0_0j4
  · exact n11082_0_0j5
  · exact n11082_0_0j6
  · exact n11082_0_0j7
  · exact n11082_0_0j8
  · exact n11082_0_0j9
  · exact n11082_0_0j10
private theorem n11083_0_0j0 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t0
private theorem n11083_0_0j1 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t1
private theorem n11083_0_0j2 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t2
private theorem n11083_0_0j3 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t3
private theorem n11083_0_0j5 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t5
private theorem n11083_0_0j6 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11083_0_0v (fun _ => activeSpan138) n11083_0_0t6
private theorem n11083_0_0j7 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t7
private theorem n11083_0_0j8 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t8
private theorem n11083_0_0j9 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11083_0_0v (by simp) n11083_0_0t9
private theorem n11083_0_0j4 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11083_valid endpointValue11084_valid endpointPass11083_4
private theorem n11083_0_0j10 : SpanFeatureComponent (atomOwner ⟨11083,by decide⟩) 138 (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) (⟨61342669,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11083_valid endpointValue11084_valid endpointPass11083_10
theorem atomReplay11083 : Numerics.SpanFeatureBounds (atomOwner ⟨11083,by decide⟩) (atomSpan ⟨11083,by decide⟩) (atomLeft ⟨11083,by decide⟩) (atomRight ⟨11083,by decide⟩) := by
  have hs : atomSpan ⟨11083,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11083,by decide⟩ = (⟨3925825901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11083,by decide⟩ = (⟨61342669,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11083_0_0j0
  · exact n11083_0_0j1
  · exact n11083_0_0j2
  · exact n11083_0_0j3
  · exact n11083_0_0j4
  · exact n11083_0_0j5
  · exact n11083_0_0j6
  · exact n11083_0_0j7
  · exact n11083_0_0j8
  · exact n11083_0_0j9
  · exact n11083_0_0j10
private theorem n11084_0_0j0 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t0
private theorem n11084_0_0j1 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t1
private theorem n11084_0_0j2 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t2
private theorem n11084_0_0j3 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t3
private theorem n11084_0_0j5 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t5
private theorem n11084_0_0j6 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11084_0_0v (fun _ => activeSpan138) n11084_0_0t6
private theorem n11084_0_0j7 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t7
private theorem n11084_0_0j8 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t8
private theorem n11084_0_0j9 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11084_0_0v (by simp) n11084_0_0t9
private theorem n11084_0_0j4 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11084_valid endpointValue11085_valid endpointPass11084_4
private theorem n11084_0_0j10 : SpanFeatureComponent (atomOwner ⟨11084,by decide⟩) 138 (⟨61342669,88473600,by decide,by decide⟩ : ℚ) (⟨145408721,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11084_valid endpointValue11085_valid endpointPass11084_10
theorem atomReplay11084 : Numerics.SpanFeatureBounds (atomOwner ⟨11084,by decide⟩) (atomSpan ⟨11084,by decide⟩) (atomLeft ⟨11084,by decide⟩) (atomRight ⟨11084,by decide⟩) := by
  have hs : atomSpan ⟨11084,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11084,by decide⟩ = (⟨61342669,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11084,by decide⟩ = (⟨145408721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11084_0_0j0
  · exact n11084_0_0j1
  · exact n11084_0_0j2
  · exact n11084_0_0j3
  · exact n11084_0_0j4
  · exact n11084_0_0j5
  · exact n11084_0_0j6
  · exact n11084_0_0j7
  · exact n11084_0_0j8
  · exact n11084_0_0j9
  · exact n11084_0_0j10
private theorem n11085_0_0j0 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t0
private theorem n11085_0_0j1 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t1
private theorem n11085_0_0j2 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t2
private theorem n11085_0_0j3 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t3
private theorem n11085_0_0j5 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t5
private theorem n11085_0_0j6 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11085_0_0v (fun _ => activeSpan138) n11085_0_0t6
private theorem n11085_0_0j7 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t7
private theorem n11085_0_0j8 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t8
private theorem n11085_0_0j9 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11085_0_0v (by simp) n11085_0_0t9
private theorem n11085_0_0j4 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11085_valid endpointValue11086_valid endpointPass11085_4
private theorem n11085_0_0j10 : SpanFeatureComponent (atomOwner ⟨11085,by decide⟩) 138 (⟨145408721,209715200,by decide,by decide⟩ : ℚ) (⟨490767481,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11085_valid endpointValue11086_valid endpointPass11085_10
theorem atomReplay11085 : Numerics.SpanFeatureBounds (atomOwner ⟨11085,by decide⟩) (atomSpan ⟨11085,by decide⟩) (atomLeft ⟨11085,by decide⟩) (atomRight ⟨11085,by decide⟩) := by
  have hs : atomSpan ⟨11085,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11085,by decide⟩ = (⟨145408721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11085,by decide⟩ = (⟨490767481,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11085_0_0j0
  · exact n11085_0_0j1
  · exact n11085_0_0j2
  · exact n11085_0_0j3
  · exact n11085_0_0j4
  · exact n11085_0_0j5
  · exact n11085_0_0j6
  · exact n11085_0_0j7
  · exact n11085_0_0j8
  · exact n11085_0_0j9
  · exact n11085_0_0j10
private theorem n11086_0_0j0 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t0
private theorem n11086_0_0j1 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t1
private theorem n11086_0_0j2 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t2
private theorem n11086_0_0j3 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t3
private theorem n11086_0_0j5 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t5
private theorem n11086_0_0j6 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11086_0_0v (fun _ => activeSpan138) n11086_0_0t6
private theorem n11086_0_0j7 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t7
private theorem n11086_0_0j8 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t8
private theorem n11086_0_0j9 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11086_0_0v (by simp) n11086_0_0t9
private theorem n11086_0_0j4 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11086_valid endpointValue11087_valid endpointPass11086_4
private theorem n11086_0_0j10 : SpanFeatureComponent (atomOwner ⟨11086,by decide⟩) 138 (⟨490767481,707788800,by decide,by decide⟩ : ℚ) (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11086_valid endpointValue11087_valid endpointPass11086_10
theorem atomReplay11086 : Numerics.SpanFeatureBounds (atomOwner ⟨11086,by decide⟩) (atomSpan ⟨11086,by decide⟩) (atomLeft ⟨11086,by decide⟩) (atomRight ⟨11086,by decide⟩) := by
  have hs : atomSpan ⟨11086,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11086,by decide⟩ = (⟨490767481,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11086,by decide⟩ = (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11086_0_0j0
  · exact n11086_0_0j1
  · exact n11086_0_0j2
  · exact n11086_0_0j3
  · exact n11086_0_0j4
  · exact n11086_0_0j5
  · exact n11086_0_0j6
  · exact n11086_0_0j7
  · exact n11086_0_0j8
  · exact n11086_0_0j9
  · exact n11086_0_0j10
private theorem n11087_0_0j0 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t0
private theorem n11087_0_0j1 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t1
private theorem n11087_0_0j2 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t2
private theorem n11087_0_0j3 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t3
private theorem n11087_0_0j5 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t5
private theorem n11087_0_0j6 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11087_0_0v (fun _ => activeSpan138) n11087_0_0t6
private theorem n11087_0_0j7 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t7
private theorem n11087_0_0j8 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t8
private theorem n11087_0_0j9 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11087_0_0v (by simp) n11087_0_0t9
private theorem n11087_0_0j4 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11087_valid endpointValue11088_valid endpointPass11087_4
private theorem n11087_0_0j10 : SpanFeatureComponent (atomOwner ⟨11087,by decide⟩) 138 (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) (⟨35503,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11087_valid endpointValue11088_valid endpointPass11087_10
theorem atomReplay11087 : Numerics.SpanFeatureBounds (atomOwner ⟨11087,by decide⟩) (atomSpan ⟨11087,by decide⟩) (atomLeft ⟨11087,by decide⟩) (atomRight ⟨11087,by decide⟩) := by
  have hs : atomSpan ⟨11087,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11087,by decide⟩ = (⟨3926243953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11087,by decide⟩ = (⟨35503,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11087_0_0j0
  · exact n11087_0_0j1
  · exact n11087_0_0j2
  · exact n11087_0_0j3
  · exact n11087_0_0j4
  · exact n11087_0_0j5
  · exact n11087_0_0j6
  · exact n11087_0_0j7
  · exact n11087_0_0j8
  · exact n11087_0_0j9
  · exact n11087_0_0j10
private theorem n11088_0_0j0 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t0
private theorem n11088_0_0j1 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t1
private theorem n11088_0_0j2 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t2
private theorem n11088_0_0j3 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t3
private theorem n11088_0_0j5 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t5
private theorem n11088_0_0j6 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11088_0_0v (fun _ => activeSpan138) n11088_0_0t6
private theorem n11088_0_0j7 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t7
private theorem n11088_0_0j8 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t8
private theorem n11088_0_0j9 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11088_0_0v (by simp) n11088_0_0t9
private theorem n11088_0_0j4 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11088_valid endpointValue11089_valid endpointPass11088_4
private theorem n11088_0_0j10 : SpanFeatureComponent (atomOwner ⟨11088,by decide⟩) 138 (⟨35503,51200,by decide,by decide⟩ : ℚ) (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11088_valid endpointValue11089_valid endpointPass11088_10
theorem atomReplay11088 : Numerics.SpanFeatureBounds (atomOwner ⟨11088,by decide⟩) (atomSpan ⟨11088,by decide⟩) (atomLeft ⟨11088,by decide⟩) (atomRight ⟨11088,by decide⟩) := by
  have hs : atomSpan ⟨11088,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11088,by decide⟩ = (⟨35503,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11088,by decide⟩ = (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11088_0_0j0
  · exact n11088_0_0j1
  · exact n11088_0_0j2
  · exact n11088_0_0j3
  · exact n11088_0_0j4
  · exact n11088_0_0j5
  · exact n11088_0_0j6
  · exact n11088_0_0j7
  · exact n11088_0_0j8
  · exact n11088_0_0j9
  · exact n11088_0_0j10
private theorem n11089_0_0j0 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t0
private theorem n11089_0_0j1 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t1
private theorem n11089_0_0j2 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t2
private theorem n11089_0_0j3 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t3
private theorem n11089_0_0j5 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t5
private theorem n11089_0_0j6 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11089_0_0v (fun _ => activeSpan138) n11089_0_0t6
private theorem n11089_0_0j7 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t7
private theorem n11089_0_0j8 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t8
private theorem n11089_0_0j9 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11089_0_0v (by simp) n11089_0_0t9
private theorem n11089_0_0j4 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11089_valid endpointValue11090_valid endpointPass11089_4
private theorem n11089_0_0j10 : SpanFeatureComponent (atomOwner ⟨11089,by decide⟩) 138 (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) (⟨490819319,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11089_valid endpointValue11090_valid endpointPass11089_10
theorem atomReplay11089 : Numerics.SpanFeatureBounds (atomOwner ⟨11089,by decide⟩) (atomSpan ⟨11089,by decide⟩) (atomLeft ⟨11089,by decide⟩) (atomRight ⟨11089,by decide⟩) := by
  have hs : atomSpan ⟨11089,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11089,by decide⟩ = (⟨3926451311,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11089,by decide⟩ = (⟨490819319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11089_0_0j0
  · exact n11089_0_0j1
  · exact n11089_0_0j2
  · exact n11089_0_0j3
  · exact n11089_0_0j4
  · exact n11089_0_0j5
  · exact n11089_0_0j6
  · exact n11089_0_0j7
  · exact n11089_0_0j8
  · exact n11089_0_0j9
  · exact n11089_0_0j10
private theorem n11090_0_0j0 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t0
private theorem n11090_0_0j1 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t1
private theorem n11090_0_0j2 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t2
private theorem n11090_0_0j3 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t3
private theorem n11090_0_0j5 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t5
private theorem n11090_0_0j6 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11090_0_0v (fun _ => activeSpan138) n11090_0_0t6
private theorem n11090_0_0j7 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t7
private theorem n11090_0_0j8 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t8
private theorem n11090_0_0j9 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11090_0_0v (by simp) n11090_0_0t9
private theorem n11090_0_0j4 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11090_valid endpointValue11091_valid endpointPass11090_4
private theorem n11090_0_0j10 : SpanFeatureComponent (atomOwner ⟨11090,by decide⟩) 138 (⟨490819319,707788800,by decide,by decide⟩ : ℚ) (⟨145431759,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11090_valid endpointValue11091_valid endpointPass11090_10
theorem atomReplay11090 : Numerics.SpanFeatureBounds (atomOwner ⟨11090,by decide⟩) (atomSpan ⟨11090,by decide⟩) (atomLeft ⟨11090,by decide⟩) (atomRight ⟨11090,by decide⟩) := by
  have hs : atomSpan ⟨11090,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11090,by decide⟩ = (⟨490819319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11090,by decide⟩ = (⟨145431759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11090_0_0j0
  · exact n11090_0_0j1
  · exact n11090_0_0j2
  · exact n11090_0_0j3
  · exact n11090_0_0j4
  · exact n11090_0_0j5
  · exact n11090_0_0j6
  · exact n11090_0_0j7
  · exact n11090_0_0j8
  · exact n11090_0_0j9
  · exact n11090_0_0j10
private theorem n11091_0_0j0 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t0
private theorem n11091_0_0j1 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t1
private theorem n11091_0_0j2 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t2
private theorem n11091_0_0j3 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t3
private theorem n11091_0_0j5 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t5
private theorem n11091_0_0j6 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11091_0_0v (fun _ => activeSpan138) n11091_0_0t6
private theorem n11091_0_0j7 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t7
private theorem n11091_0_0j8 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t8
private theorem n11091_0_0j9 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11091_0_0v (by simp) n11091_0_0t9
private theorem n11091_0_0j4 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11091_valid endpointValue11092_valid endpointPass11091_4
private theorem n11091_0_0j10 : SpanFeatureComponent (atomOwner ⟨11091,by decide⟩) 138 (⟨145431759,209715200,by decide,by decide⟩ : ℚ) (⟨61355627,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11091_valid endpointValue11092_valid endpointPass11091_10
theorem atomReplay11091 : Numerics.SpanFeatureBounds (atomOwner ⟨11091,by decide⟩) (atomSpan ⟨11091,by decide⟩) (atomLeft ⟨11091,by decide⟩) (atomRight ⟨11091,by decide⟩) := by
  have hs : atomSpan ⟨11091,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11091,by decide⟩ = (⟨145431759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11091,by decide⟩ = (⟨61355627,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11091_0_0j0
  · exact n11091_0_0j1
  · exact n11091_0_0j2
  · exact n11091_0_0j3
  · exact n11091_0_0j4
  · exact n11091_0_0j5
  · exact n11091_0_0j6
  · exact n11091_0_0j7
  · exact n11091_0_0j8
  · exact n11091_0_0j9
  · exact n11091_0_0j10
private theorem n11092_0_0j0 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t0
private theorem n11092_0_0j1 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t1
private theorem n11092_0_0j2 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t2
private theorem n11092_0_0j3 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t3
private theorem n11092_0_0j5 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t5
private theorem n11092_0_0j6 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11092_0_0v (fun _ => activeSpan138) n11092_0_0t6
private theorem n11092_0_0j7 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t7
private theorem n11092_0_0j8 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t8
private theorem n11092_0_0j9 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11092_0_0v (by simp) n11092_0_0t9
private theorem n11092_0_0j4 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11092_valid endpointValue11093_valid endpointPass11092_4
private theorem n11092_0_0j10 : SpanFeatureComponent (atomOwner ⟨11092,by decide⟩) 138 (⟨61355627,88473600,by decide,by decide⟩ : ℚ) (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11092_valid endpointValue11093_valid endpointPass11092_10
theorem atomReplay11092 : Numerics.SpanFeatureBounds (atomOwner ⟨11092,by decide⟩) (atomSpan ⟨11092,by decide⟩) (atomLeft ⟨11092,by decide⟩) (atomRight ⟨11092,by decide⟩) := by
  have hs : atomSpan ⟨11092,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11092,by decide⟩ = (⟨61355627,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11092,by decide⟩ = (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11092_0_0j0
  · exact n11092_0_0j1
  · exact n11092_0_0j2
  · exact n11092_0_0j3
  · exact n11092_0_0j4
  · exact n11092_0_0j5
  · exact n11092_0_0j6
  · exact n11092_0_0j7
  · exact n11092_0_0j8
  · exact n11092_0_0j9
  · exact n11092_0_0j10
private theorem n11093_0_0j0 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t0
private theorem n11093_0_0j1 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t1
private theorem n11093_0_0j2 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t2
private theorem n11093_0_0j3 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t3
private theorem n11093_0_0j5 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t5
private theorem n11093_0_0j6 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11093_0_0v (fun _ => activeSpan138) n11093_0_0t6
private theorem n11093_0_0j7 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t7
private theorem n11093_0_0j8 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t8
private theorem n11093_0_0j9 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11093_0_0v (by simp) n11093_0_0t9
private theorem n11093_0_0j4 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11093_valid endpointValue11094_valid endpointPass11093_4
private theorem n11093_0_0j10 : SpanFeatureComponent (atomOwner ⟨11093,by decide⟩) 138 (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) (⟨18180391,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11093_valid endpointValue11094_valid endpointPass11093_10
theorem atomReplay11093 : Numerics.SpanFeatureBounds (atomOwner ⟨11093,by decide⟩) (atomSpan ⟨11093,by decide⟩) (atomLeft ⟨11093,by decide⟩) (atomRight ⟨11093,by decide⟩) := by
  have hs : atomSpan ⟨11093,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11093,by decide⟩ = (⟨3926862451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11093,by decide⟩ = (⟨18180391,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11093_0_0j0
  · exact n11093_0_0j1
  · exact n11093_0_0j2
  · exact n11093_0_0j3
  · exact n11093_0_0j4
  · exact n11093_0_0j5
  · exact n11093_0_0j6
  · exact n11093_0_0j7
  · exact n11093_0_0j8
  · exact n11093_0_0j9
  · exact n11093_0_0j10
private theorem n11094_0_0j0 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t0
private theorem n11094_0_0j1 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t1
private theorem n11094_0_0j2 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t2
private theorem n11094_0_0j3 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t3
private theorem n11094_0_0j5 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t5
private theorem n11094_0_0j6 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11094_0_0v (fun _ => activeSpan138) n11094_0_0t6
private theorem n11094_0_0j7 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t7
private theorem n11094_0_0j8 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t8
private theorem n11094_0_0j9 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11094_0_0v (by simp) n11094_0_0t9
private theorem n11094_0_0j4 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11094_valid endpointValue11095_valid endpointPass11094_4
private theorem n11094_0_0j10 : SpanFeatureComponent (atomOwner ⟨11094,by decide⟩) 138 (⟨18180391,26214400,by decide,by decide⟩ : ℚ) (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11094_valid endpointValue11095_valid endpointPass11094_10
theorem atomReplay11094 : Numerics.SpanFeatureBounds (atomOwner ⟨11094,by decide⟩) (atomSpan ⟨11094,by decide⟩) (atomLeft ⟨11094,by decide⟩) (atomRight ⟨11094,by decide⟩) := by
  have hs : atomSpan ⟨11094,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11094,by decide⟩ = (⟨18180391,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11094,by decide⟩ = (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11094_0_0j0
  · exact n11094_0_0j1
  · exact n11094_0_0j2
  · exact n11094_0_0j3
  · exact n11094_0_0j4
  · exact n11094_0_0j5
  · exact n11094_0_0j6
  · exact n11094_0_0j7
  · exact n11094_0_0j8
  · exact n11094_0_0j9
  · exact n11094_0_0j10
private theorem n11095_0_0j0 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t0
private theorem n11095_0_0j1 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t1
private theorem n11095_0_0j2 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t2
private theorem n11095_0_0j3 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t3
private theorem n11095_0_0j5 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t5
private theorem n11095_0_0j6 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11095_0_0v (fun _ => activeSpan138) n11095_0_0t6
private theorem n11095_0_0j7 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t7
private theorem n11095_0_0j8 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t8
private theorem n11095_0_0j9 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11095_0_0v (by simp) n11095_0_0t9
private theorem n11095_0_0j4 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11095_valid endpointValue11096_valid endpointPass11095_4
private theorem n11095_0_0j10 : SpanFeatureComponent (atomOwner ⟨11095,by decide⟩) 138 (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) (⟨7670249,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11095_valid endpointValue11096_valid endpointPass11095_10
theorem atomReplay11095 : Numerics.SpanFeatureBounds (atomOwner ⟨11095,by decide⟩) (atomSpan ⟨11095,by decide⟩) (atomLeft ⟨11095,by decide⟩) (atomRight ⟨11095,by decide⟩) := by
  have hs : atomSpan ⟨11095,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11095,by decide⟩ = (⟨3927066137,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11095,by decide⟩ = (⟨7670249,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11095_0_0j0
  · exact n11095_0_0j1
  · exact n11095_0_0j2
  · exact n11095_0_0j3
  · exact n11095_0_0j4
  · exact n11095_0_0j5
  · exact n11095_0_0j6
  · exact n11095_0_0j7
  · exact n11095_0_0j8
  · exact n11095_0_0j9
  · exact n11095_0_0j10
private theorem n11096_0_0j0 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t0
private theorem n11096_0_0j1 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t1
private theorem n11096_0_0j2 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t2
private theorem n11096_0_0j3 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t3
private theorem n11096_0_0j5 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t5
private theorem n11096_0_0j6 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11096_0_0v (fun _ => activeSpan138) n11096_0_0t6
private theorem n11096_0_0j7 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t7
private theorem n11096_0_0j8 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t8
private theorem n11096_0_0j9 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11096_0_0v (by simp) n11096_0_0t9
private theorem n11096_0_0j4 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11096_valid endpointValue11097_valid endpointPass11096_4
private theorem n11096_0_0j10 : SpanFeatureComponent (atomOwner ⟨11096,by decide⟩) 138 (⟨7670249,11059200,by decide,by decide⟩ : ℚ) (⟨145454389,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11096_valid endpointValue11097_valid endpointPass11096_10
theorem atomReplay11096 : Numerics.SpanFeatureBounds (atomOwner ⟨11096,by decide⟩) (atomSpan ⟨11096,by decide⟩) (atomLeft ⟨11096,by decide⟩) (atomRight ⟨11096,by decide⟩) := by
  have hs : atomSpan ⟨11096,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11096,by decide⟩ = (⟨7670249,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11096,by decide⟩ = (⟨145454389,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11096_0_0j0
  · exact n11096_0_0j1
  · exact n11096_0_0j2
  · exact n11096_0_0j3
  · exact n11096_0_0j4
  · exact n11096_0_0j5
  · exact n11096_0_0j6
  · exact n11096_0_0j7
  · exact n11096_0_0j8
  · exact n11096_0_0j9
  · exact n11096_0_0j10
private theorem n11097_0_0j0 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t0
private theorem n11097_0_0j1 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t1
private theorem n11097_0_0j2 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t2
private theorem n11097_0_0j3 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t3
private theorem n11097_0_0j5 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t5
private theorem n11097_0_0j6 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11097_0_0v (fun _ => activeSpan138) n11097_0_0t6
private theorem n11097_0_0j7 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t7
private theorem n11097_0_0j8 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t8
private theorem n11097_0_0j9 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11097_0_0v (by simp) n11097_0_0t9
private theorem n11097_0_0j4 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11097_valid endpointValue11098_valid endpointPass11097_4
private theorem n11097_0_0j10 : SpanFeatureComponent (atomOwner ⟨11097,by decide⟩) 138 (⟨145454389,209715200,by decide,by decide⟩ : ℚ) (⟨490921147,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11097_valid endpointValue11098_valid endpointPass11097_10
theorem atomReplay11097 : Numerics.SpanFeatureBounds (atomOwner ⟨11097,by decide⟩) (atomSpan ⟨11097,by decide⟩) (atomLeft ⟨11097,by decide⟩) (atomRight ⟨11097,by decide⟩) := by
  have hs : atomSpan ⟨11097,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11097,by decide⟩ = (⟨145454389,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11097,by decide⟩ = (⟨490921147,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11097_0_0j0
  · exact n11097_0_0j1
  · exact n11097_0_0j2
  · exact n11097_0_0j3
  · exact n11097_0_0j4
  · exact n11097_0_0j5
  · exact n11097_0_0j6
  · exact n11097_0_0j7
  · exact n11097_0_0j8
  · exact n11097_0_0j9
  · exact n11097_0_0j10
private theorem n11098_0_0j0 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t0
private theorem n11098_0_0j1 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t1
private theorem n11098_0_0j2 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t2
private theorem n11098_0_0j3 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t3
private theorem n11098_0_0j5 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t5
private theorem n11098_0_0j6 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11098_0_0v (fun _ => activeSpan138) n11098_0_0t6
private theorem n11098_0_0j7 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t7
private theorem n11098_0_0j8 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t8
private theorem n11098_0_0j9 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11098_0_0v (by simp) n11098_0_0t9
private theorem n11098_0_0j4 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11098_valid endpointValue11099_valid endpointPass11098_4
private theorem n11098_0_0j10 : SpanFeatureComponent (atomOwner ⟨11098,by decide⟩) 138 (⟨490921147,707788800,by decide,by decide⟩ : ℚ) (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11098_valid endpointValue11099_valid endpointPass11098_10
theorem atomReplay11098 : Numerics.SpanFeatureBounds (atomOwner ⟨11098,by decide⟩) (atomSpan ⟨11098,by decide⟩) (atomLeft ⟨11098,by decide⟩) (atomRight ⟨11098,by decide⟩) := by
  have hs : atomSpan ⟨11098,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11098,by decide⟩ = (⟨490921147,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11098,by decide⟩ = (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11098_0_0j0
  · exact n11098_0_0j1
  · exact n11098_0_0j2
  · exact n11098_0_0j3
  · exact n11098_0_0j4
  · exact n11098_0_0j5
  · exact n11098_0_0j6
  · exact n11098_0_0j7
  · exact n11098_0_0j8
  · exact n11098_0_0j9
  · exact n11098_0_0j10
private theorem n11099_0_0j0 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t0
private theorem n11099_0_0j1 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t1
private theorem n11099_0_0j2 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t2
private theorem n11099_0_0j3 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t3
private theorem n11099_0_0j5 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t5
private theorem n11099_0_0j6 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11099_0_0v (fun _ => activeSpan138) n11099_0_0t6
private theorem n11099_0_0j7 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t7
private theorem n11099_0_0j8 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t8
private theorem n11099_0_0j9 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11099_0_0v (by simp) n11099_0_0t9
private theorem n11099_0_0j4 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11099_valid endpointValue11100_valid endpointPass11099_4
private theorem n11099_0_0j10 : SpanFeatureComponent (atomOwner ⟨11099,by decide⟩) 138 (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) (⟨2272899,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11099_valid endpointValue11100_valid endpointPass11099_10
theorem atomReplay11099 : Numerics.SpanFeatureBounds (atomOwner ⟨11099,by decide⟩) (atomSpan ⟨11099,by decide⟩) (atomLeft ⟨11099,by decide⟩) (atomRight ⟨11099,by decide⟩) := by
  have hs : atomSpan ⟨11099,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11099,by decide⟩ = (⟨3927469501,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11099,by decide⟩ = (⟨2272899,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11099_0_0j0
  · exact n11099_0_0j1
  · exact n11099_0_0j2
  · exact n11099_0_0j3
  · exact n11099_0_0j4
  · exact n11099_0_0j5
  · exact n11099_0_0j6
  · exact n11099_0_0j7
  · exact n11099_0_0j8
  · exact n11099_0_0j9
  · exact n11099_0_0j10
private theorem n11100_0_0j0 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t0
private theorem n11100_0_0j1 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t1
private theorem n11100_0_0j2 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t2
private theorem n11100_0_0j3 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t3
private theorem n11100_0_0j5 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t5
private theorem n11100_0_0j6 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11100_0_0v (fun _ => activeSpan138) n11100_0_0t6
private theorem n11100_0_0j7 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t7
private theorem n11100_0_0j8 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t8
private theorem n11100_0_0j9 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11100_0_0v (by simp) n11100_0_0t9
private theorem n11100_0_0j4 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11100_valid endpointValue11101_valid endpointPass11100_4
private theorem n11100_0_0j10 : SpanFeatureComponent (atomOwner ⟨11100,by decide⟩) 138 (⟨2272899,3276800,by decide,by decide⟩ : ℚ) (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11100_valid endpointValue11101_valid endpointPass11100_10
theorem atomReplay11100 : Numerics.SpanFeatureBounds (atomOwner ⟨11100,by decide⟩) (atomSpan ⟨11100,by decide⟩) (atomLeft ⟨11100,by decide⟩) (atomRight ⟨11100,by decide⟩) := by
  have hs : atomSpan ⟨11100,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11100,by decide⟩ = (⟨2272899,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11100,by decide⟩ = (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11100_0_0j0
  · exact n11100_0_0j1
  · exact n11100_0_0j2
  · exact n11100_0_0j3
  · exact n11100_0_0j4
  · exact n11100_0_0j5
  · exact n11100_0_0j6
  · exact n11100_0_0j7
  · exact n11100_0_0j8
  · exact n11100_0_0j9
  · exact n11100_0_0j10
private theorem n11101_0_0j0 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t0
private theorem n11101_0_0j1 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t1
private theorem n11101_0_0j2 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t2
private theorem n11101_0_0j3 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t3
private theorem n11101_0_0j5 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t5
private theorem n11101_0_0j6 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11101_0_0v (fun _ => activeSpan138) n11101_0_0t6
private theorem n11101_0_0j7 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t7
private theorem n11101_0_0j8 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t8
private theorem n11101_0_0j9 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11101_0_0v (by simp) n11101_0_0t9
private theorem n11101_0_0j4 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11101_valid endpointValue11102_valid endpointPass11101_4
private theorem n11101_0_0j10 : SpanFeatureComponent (atomOwner ⟨11101,by decide⟩) 138 (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) (⟨490971041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11101_valid endpointValue11102_valid endpointPass11101_10
theorem atomReplay11101 : Numerics.SpanFeatureBounds (atomOwner ⟨11101,by decide⟩) (atomSpan ⟨11101,by decide⟩) (atomLeft ⟨11101,by decide⟩) (atomRight ⟨11101,by decide⟩) := by
  have hs : atomSpan ⟨11101,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11101,by decide⟩ = (⟨3927669083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11101,by decide⟩ = (⟨490971041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11101_0_0j0
  · exact n11101_0_0j1
  · exact n11101_0_0j2
  · exact n11101_0_0j3
  · exact n11101_0_0j4
  · exact n11101_0_0j5
  · exact n11101_0_0j6
  · exact n11101_0_0j7
  · exact n11101_0_0j8
  · exact n11101_0_0j9
  · exact n11101_0_0j10
private theorem n11102_0_0j0 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t0
private theorem n11102_0_0j1 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t1
private theorem n11102_0_0j2 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t2
private theorem n11102_0_0j3 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t3
private theorem n11102_0_0j5 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t5
private theorem n11102_0_0j6 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11102_0_0v (fun _ => activeSpan138) n11102_0_0t6
private theorem n11102_0_0j7 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t7
private theorem n11102_0_0j8 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t8
private theorem n11102_0_0j9 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11102_0_0v (by simp) n11102_0_0t9
private theorem n11102_0_0j4 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11102_valid endpointValue11103_valid endpointPass11102_4
private theorem n11102_0_0j10 : SpanFeatureComponent (atomOwner ⟨11102,by decide⟩) 138 (⟨490971041,707788800,by decide,by decide⟩ : ℚ) (⟨145476563,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11102_valid endpointValue11103_valid endpointPass11102_10
theorem atomReplay11102 : Numerics.SpanFeatureBounds (atomOwner ⟨11102,by decide⟩) (atomSpan ⟨11102,by decide⟩) (atomLeft ⟨11102,by decide⟩) (atomRight ⟨11102,by decide⟩) := by
  have hs : atomSpan ⟨11102,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11102,by decide⟩ = (⟨490971041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11102,by decide⟩ = (⟨145476563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11102_0_0j0
  · exact n11102_0_0j1
  · exact n11102_0_0j2
  · exact n11102_0_0j3
  · exact n11102_0_0j4
  · exact n11102_0_0j5
  · exact n11102_0_0j6
  · exact n11102_0_0j7
  · exact n11102_0_0j8
  · exact n11102_0_0j9
  · exact n11102_0_0j10
private theorem n11103_0_0j0 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t0
private theorem n11103_0_0j1 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t1
private theorem n11103_0_0j2 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t2
private theorem n11103_0_0j3 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t3
private theorem n11103_0_0j5 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t5
private theorem n11103_0_0j6 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11103_0_0v (fun _ => activeSpan138) n11103_0_0t6
private theorem n11103_0_0j7 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t7
private theorem n11103_0_0j8 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t8
private theorem n11103_0_0j9 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11103_0_0v (by simp) n11103_0_0t9
private theorem n11103_0_0j4 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11103_valid endpointValue11104_valid endpointPass11103_4
private theorem n11103_0_0j10 : SpanFeatureComponent (atomOwner ⟨11103,by decide⟩) 138 (⟨145476563,209715200,by decide,by decide⟩ : ℚ) (⟨1873,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11103_valid endpointValue11104_valid endpointPass11103_10
theorem atomReplay11103 : Numerics.SpanFeatureBounds (atomOwner ⟨11103,by decide⟩) (atomSpan ⟨11103,by decide⟩) (atomLeft ⟨11103,by decide⟩) (atomRight ⟨11103,by decide⟩) := by
  have hs : atomSpan ⟨11103,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11103,by decide⟩ = (⟨145476563,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11103,by decide⟩ = (⟨1873,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11103_0_0j0
  · exact n11103_0_0j1
  · exact n11103_0_0j2
  · exact n11103_0_0j3
  · exact n11103_0_0j4
  · exact n11103_0_0j5
  · exact n11103_0_0j6
  · exact n11103_0_0j7
  · exact n11103_0_0j8
  · exact n11103_0_0j9
  · exact n11103_0_0j10

theorem replayPart346 : CoversIndices AtomReplayed 11072 11104 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11072 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11072
  · intro h
    exact atomReplay11073
  · intro h
    exact atomReplay11074
  · intro h
    exact atomReplay11075
  · intro h
    exact atomReplay11076
  · intro h
    exact atomReplay11077
  · intro h
    exact atomReplay11078
  · intro h
    exact atomReplay11079
  · intro h
    exact atomReplay11080
  · intro h
    exact atomReplay11081
  · intro h
    exact atomReplay11082
  · intro h
    exact atomReplay11083
  · intro h
    exact atomReplay11084
  · intro h
    exact atomReplay11085
  · intro h
    exact atomReplay11086
  · intro h
    exact atomReplay11087
  · intro h
    exact atomReplay11088
  · intro h
    exact atomReplay11089
  · intro h
    exact atomReplay11090
  · intro h
    exact atomReplay11091
  · intro h
    exact atomReplay11092
  · intro h
    exact atomReplay11093
  · intro h
    exact atomReplay11094
  · intro h
    exact atomReplay11095
  · intro h
    exact atomReplay11096
  · intro h
    exact atomReplay11097
  · intro h
    exact atomReplay11098
  · intro h
    exact atomReplay11099
  · intro h
    exact atomReplay11100
  · intro h
    exact atomReplay11101
  · intro h
    exact atomReplay11102
  · intro h
    exact atomReplay11103
end Frankl.CertificateFeature
