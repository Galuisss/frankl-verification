import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part274
import Frankl.CertificateFeatureReplay.Part272
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8768_0_0j0 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t0
private theorem n8768_0_0j1 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t1
private theorem n8768_0_0j2 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t2
private theorem n8768_0_0j3 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t3
private theorem n8768_0_0j5 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t5
private theorem n8768_0_0j6 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8768_0_0v (fun _ => activeSpan134) n8768_0_0t6
private theorem n8768_0_0j7 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t7
private theorem n8768_0_0j8 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t8
private theorem n8768_0_0j9 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8768_0_0v (by simp) n8768_0_0t9
private theorem n8768_0_0j4 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8768_valid endpointValue8769_valid endpointPass8768_4
private theorem n8768_0_0j10 : SpanFeatureComponent (atomOwner ⟨8768,by decide⟩) 134 (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) (⟨475160671,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8768_valid endpointValue8769_valid endpointPass8768_10
theorem atomReplay8768 : Numerics.SpanFeatureBounds (atomOwner ⟨8768,by decide⟩) (atomSpan ⟨8768,by decide⟩) (atomLeft ⟨8768,by decide⟩) (atomRight ⟨8768,by decide⟩) := by
  have hs : atomSpan ⟨8768,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8768,by decide⟩ = (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8768,by decide⟩ = (⟨475160671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8768_0_0j0
  · exact n8768_0_0j1
  · exact n8768_0_0j2
  · exact n8768_0_0j3
  · exact n8768_0_0j4
  · exact n8768_0_0j5
  · exact n8768_0_0j6
  · exact n8768_0_0j7
  · exact n8768_0_0j8
  · exact n8768_0_0j9
  · exact n8768_0_0j10
private theorem n8769_0_0j0 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t0
private theorem n8769_0_0j1 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t1
private theorem n8769_0_0j2 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t2
private theorem n8769_0_0j3 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t3
private theorem n8769_0_0j5 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t5
private theorem n8769_0_0j6 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8769_0_0v (fun _ => activeSpan134) n8769_0_0t6
private theorem n8769_0_0j7 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t7
private theorem n8769_0_0j8 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t8
private theorem n8769_0_0j9 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8769_0_0v (by simp) n8769_0_0t9
private theorem n8769_0_0j4 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8769_valid endpointValue8770_valid endpointPass8769_4
private theorem n8769_0_0j10 : SpanFeatureComponent (atomOwner ⟨8769,by decide⟩) 134 (⟨475160671,707788800,by decide,by decide⟩ : ℚ) (⟨225264293,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8769_valid endpointValue8770_valid endpointPass8769_10
theorem atomReplay8769 : Numerics.SpanFeatureBounds (atomOwner ⟨8769,by decide⟩) (atomSpan ⟨8769,by decide⟩) (atomLeft ⟨8769,by decide⟩) (atomRight ⟨8769,by decide⟩) := by
  have hs : atomSpan ⟨8769,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8769,by decide⟩ = (⟨475160671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8769,by decide⟩ = (⟨225264293,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8769_0_0j0
  · exact n8769_0_0j1
  · exact n8769_0_0j2
  · exact n8769_0_0j3
  · exact n8769_0_0j4
  · exact n8769_0_0j5
  · exact n8769_0_0j6
  · exact n8769_0_0j7
  · exact n8769_0_0j8
  · exact n8769_0_0j9
  · exact n8769_0_0j10
private theorem n8770_0_0j0 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t0
private theorem n8770_0_0j1 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t1
private theorem n8770_0_0j2 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t2
private theorem n8770_0_0j3 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t3
private theorem n8770_0_0j5 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t5
private theorem n8770_0_0j6 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8770_0_0v (fun _ => activeSpan134) n8770_0_0t6
private theorem n8770_0_0j7 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t7
private theorem n8770_0_0j8 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t8
private theorem n8770_0_0j9 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8770_0_0v (by simp) n8770_0_0t9
private theorem n8770_0_0j4 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8770_valid endpointValue8771_valid endpointPass8770_4
private theorem n8770_0_0j10 : SpanFeatureComponent (atomOwner ⟨8770,by decide⟩) 134 (⟨225264293,335544320,by decide,by decide⟩ : ℚ) (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8770_valid endpointValue8771_valid endpointPass8770_10
theorem atomReplay8770 : Numerics.SpanFeatureBounds (atomOwner ⟨8770,by decide⟩) (atomSpan ⟨8770,by decide⟩) (atomLeft ⟨8770,by decide⟩) (atomRight ⟨8770,by decide⟩) := by
  have hs : atomSpan ⟨8770,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8770,by decide⟩ = (⟨225264293,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8770,by decide⟩ = (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8770_0_0j0
  · exact n8770_0_0j1
  · exact n8770_0_0j2
  · exact n8770_0_0j3
  · exact n8770_0_0j4
  · exact n8770_0_0j5
  · exact n8770_0_0j6
  · exact n8770_0_0j7
  · exact n8770_0_0j8
  · exact n8770_0_0j9
  · exact n8770_0_0j10
private theorem n8771_0_0j0 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t0
private theorem n8771_0_0j1 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t1
private theorem n8771_0_0j2 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t2
private theorem n8771_0_0j3 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t3
private theorem n8771_0_0j5 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t5
private theorem n8771_0_0j6 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8771_0_0v (fun _ => activeSpan134) n8771_0_0t6
private theorem n8771_0_0j7 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t7
private theorem n8771_0_0j8 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t8
private theorem n8771_0_0j9 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8771_0_0v (by simp) n8771_0_0t9
private theorem n8771_0_0j4 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8771_valid endpointValue8772_valid endpointPass8771_4
private theorem n8771_0_0j10 : SpanFeatureComponent (atomOwner ⟨8771,by decide⟩) 134 (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8771_valid endpointValue8772_valid endpointPass8771_10
theorem atomReplay8771 : Numerics.SpanFeatureBounds (atomOwner ⟨8771,by decide⟩) (atomSpan ⟨8771,by decide⟩) (atomLeft ⟨8771,by decide⟩) (atomRight ⟨8771,by decide⟩) := by
  have hs : atomSpan ⟨8771,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8771,by decide⟩ = (⟨3801384613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8771,by decide⟩ = (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8771_0_0j0
  · exact n8771_0_0j1
  · exact n8771_0_0j2
  · exact n8771_0_0j3
  · exact n8771_0_0j4
  · exact n8771_0_0j5
  · exact n8771_0_0j6
  · exact n8771_0_0j7
  · exact n8771_0_0j8
  · exact n8771_0_0j9
  · exact n8771_0_0j10
private theorem n8772_0_0j0 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t0
private theorem n8772_0_0j1 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t1
private theorem n8772_0_0j2 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t2
private theorem n8772_0_0j3 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t3
private theorem n8772_0_0j5 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t5
private theorem n8772_0_0j6 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8772_0_0v (fun _ => activeSpan134) n8772_0_0t6
private theorem n8772_0_0j7 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t7
private theorem n8772_0_0j8 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t8
private theorem n8772_0_0j9 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8772_0_0v (by simp) n8772_0_0t9
private theorem n8772_0_0j4 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8772_valid endpointValue8773_valid endpointPass8772_4
private theorem n8772_0_0j10 : SpanFeatureComponent (atomOwner ⟨8772,by decide⟩) 134 (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) (⟨2199933,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8772_valid endpointValue8773_valid endpointPass8772_10
theorem atomReplay8772 : Numerics.SpanFeatureBounds (atomOwner ⟨8772,by decide⟩) (atomSpan ⟨8772,by decide⟩) (atomLeft ⟨8772,by decide⟩) (atomRight ⟨8772,by decide⟩) := by
  have hs : atomSpan ⟨8772,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8772,by decide⟩ = (⟨6082294997,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8772,by decide⟩ = (⟨2199933,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8772_0_0j0
  · exact n8772_0_0j1
  · exact n8772_0_0j2
  · exact n8772_0_0j3
  · exact n8772_0_0j4
  · exact n8772_0_0j5
  · exact n8772_0_0j6
  · exact n8772_0_0j7
  · exact n8772_0_0j8
  · exact n8772_0_0j9
  · exact n8772_0_0j10
private theorem n8773_0_0j0 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t0
private theorem n8773_0_0j1 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t1
private theorem n8773_0_0j2 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t2
private theorem n8773_0_0j3 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t3
private theorem n8773_0_0j5 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t5
private theorem n8773_0_0j6 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8773_0_0v (fun _ => activeSpan134) n8773_0_0t6
private theorem n8773_0_0j7 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t7
private theorem n8773_0_0j8 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t8
private theorem n8773_0_0j9 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8773_0_0v (by simp) n8773_0_0t9
private theorem n8773_0_0j4 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8773_valid endpointValue8774_valid endpointPass8773_4
private theorem n8773_0_0j10 : SpanFeatureComponent (atomOwner ⟨8773,by decide⟩) 134 (⟨2199933,3276800,by decide,by decide⟩ : ℚ) (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8773_valid endpointValue8774_valid endpointPass8773_10
theorem atomReplay8773 : Numerics.SpanFeatureBounds (atomOwner ⟨8773,by decide⟩) (atomSpan ⟨8773,by decide⟩) (atomLeft ⟨8773,by decide⟩) (atomRight ⟨8773,by decide⟩) := by
  have hs : atomSpan ⟨8773,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8773,by decide⟩ = (⟨2199933,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8773,by decide⟩ = (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8773_0_0j0
  · exact n8773_0_0j1
  · exact n8773_0_0j2
  · exact n8773_0_0j3
  · exact n8773_0_0j4
  · exact n8773_0_0j5
  · exact n8773_0_0j6
  · exact n8773_0_0j7
  · exact n8773_0_0j8
  · exact n8773_0_0j9
  · exact n8773_0_0j10
private theorem n8774_0_0j0 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t0
private theorem n8774_0_0j1 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t1
private theorem n8774_0_0j2 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t2
private theorem n8774_0_0j3 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t3
private theorem n8774_0_0j5 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t5
private theorem n8774_0_0j6 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8774_0_0v (fun _ => activeSpan134) n8774_0_0t6
private theorem n8774_0_0j7 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t7
private theorem n8774_0_0j8 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t8
private theorem n8774_0_0j9 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8774_0_0v (by simp) n8774_0_0t9
private theorem n8774_0_0j4 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8774_valid endpointValue8775_valid endpointPass8774_4
private theorem n8774_0_0j10 : SpanFeatureComponent (atomOwner ⟨8774,by decide⟩) 134 (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8774_valid endpointValue8775_valid endpointPass8774_10
theorem atomReplay8774 : Numerics.SpanFeatureBounds (atomOwner ⟨8774,by decide⟩) (atomSpan ⟨8774,by decide⟩) (atomLeft ⟨8774,by decide⟩) (atomRight ⟨8774,by decide⟩) := by
  have hs : atomSpan ⟨8774,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8774,by decide⟩ = (⟨30412273319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8774,by decide⟩ = (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8774_0_0j0
  · exact n8774_0_0j1
  · exact n8774_0_0j2
  · exact n8774_0_0j3
  · exact n8774_0_0j4
  · exact n8774_0_0j5
  · exact n8774_0_0j6
  · exact n8774_0_0j7
  · exact n8774_0_0j8
  · exact n8774_0_0j9
  · exact n8774_0_0j10
private theorem n8775_0_0j0 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t0
private theorem n8775_0_0j1 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t1
private theorem n8775_0_0j2 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t2
private theorem n8775_0_0j3 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t3
private theorem n8775_0_0j5 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t5
private theorem n8775_0_0j6 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8775_0_0v (fun _ => activeSpan134) n8775_0_0t6
private theorem n8775_0_0j7 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t7
private theorem n8775_0_0j8 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t8
private theorem n8775_0_0j9 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8775_0_0v (by simp) n8775_0_0t9
private theorem n8775_0_0j4 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8775_valid endpointValue8776_valid endpointPass8775_4
private theorem n8775_0_0j10 : SpanFeatureComponent (atomOwner ⟨8775,by decide⟩) 134 (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8775_valid endpointValue8776_valid endpointPass8775_10
theorem atomReplay8775 : Numerics.SpanFeatureBounds (atomOwner ⟨8775,by decide⟩) (atomSpan ⟨8775,by decide⟩) (atomLeft ⟨8775,by decide⟩) (atomRight ⟨8775,by decide⟩) := by
  have hs : atomSpan ⟨8775,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8775,by decide⟩ = (⟨760316839,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8775,by decide⟩ = (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8775_0_0j0
  · exact n8775_0_0j1
  · exact n8775_0_0j2
  · exact n8775_0_0j3
  · exact n8775_0_0j4
  · exact n8775_0_0j5
  · exact n8775_0_0j6
  · exact n8775_0_0j7
  · exact n8775_0_0j8
  · exact n8775_0_0j9
  · exact n8775_0_0j10
private theorem n8776_0_0j0 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t0
private theorem n8776_0_0j1 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t1
private theorem n8776_0_0j2 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t2
private theorem n8776_0_0j3 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t3
private theorem n8776_0_0j5 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t5
private theorem n8776_0_0j6 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8776_0_0v (fun _ => activeSpan134) n8776_0_0t6
private theorem n8776_0_0j7 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t7
private theorem n8776_0_0j8 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t8
private theorem n8776_0_0j9 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8776_0_0v (by simp) n8776_0_0t9
private theorem n8776_0_0j4 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8776_valid endpointValue8777_valid endpointPass8776_4
private theorem n8776_0_0j10 : SpanFeatureComponent (atomOwner ⟨8776,by decide⟩) 134 (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) (⟨95042113,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8776_valid endpointValue8777_valid endpointPass8776_10
theorem atomReplay8776 : Numerics.SpanFeatureBounds (atomOwner ⟨8776,by decide⟩) (atomSpan ⟨8776,by decide⟩) (atomLeft ⟨8776,by decide⟩) (atomRight ⟨8776,by decide⟩) := by
  have hs : atomSpan ⟨8776,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8776,by decide⟩ = (⟨1126410167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8776,by decide⟩ = (⟨95042113,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8776_0_0j0
  · exact n8776_0_0j1
  · exact n8776_0_0j2
  · exact n8776_0_0j3
  · exact n8776_0_0j4
  · exact n8776_0_0j5
  · exact n8776_0_0j6
  · exact n8776_0_0j7
  · exact n8776_0_0j8
  · exact n8776_0_0j9
  · exact n8776_0_0j10
private theorem n8777_0_0j0 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t0
private theorem n8777_0_0j1 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t1
private theorem n8777_0_0j2 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t2
private theorem n8777_0_0j3 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t3
private theorem n8777_0_0j5 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t5
private theorem n8777_0_0j6 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8777_0_0v (fun _ => activeSpan134) n8777_0_0t6
private theorem n8777_0_0j7 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t7
private theorem n8777_0_0j8 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t8
private theorem n8777_0_0j9 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8777_0_0v (by simp) n8777_0_0t9
private theorem n8777_0_0j4 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8777_valid endpointValue8778_valid endpointPass8777_4
private theorem n8777_0_0j10 : SpanFeatureComponent (atomOwner ⟨8777,by decide⟩) 134 (⟨95042113,141557760,by decide,by decide⟩ : ℚ) (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8777_valid endpointValue8778_valid endpointPass8777_10
theorem atomReplay8777 : Numerics.SpanFeatureBounds (atomOwner ⟨8777,by decide⟩) (atomSpan ⟨8777,by decide⟩) (atomLeft ⟨8777,by decide⟩) (atomRight ⟨8777,by decide⟩) := by
  have hs : atomSpan ⟨8777,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8777,by decide⟩ = (⟨95042113,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8777,by decide⟩ = (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8777_0_0j0
  · exact n8777_0_0j1
  · exact n8777_0_0j2
  · exact n8777_0_0j3
  · exact n8777_0_0j4
  · exact n8777_0_0j5
  · exact n8777_0_0j6
  · exact n8777_0_0j7
  · exact n8777_0_0j8
  · exact n8777_0_0j9
  · exact n8777_0_0j10
private theorem n8778_0_0j0 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t0
private theorem n8778_0_0j1 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t1
private theorem n8778_0_0j2 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t2
private theorem n8778_0_0j3 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t3
private theorem n8778_0_0j5 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t5
private theorem n8778_0_0j6 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8778_0_0v (fun _ => activeSpan134) n8778_0_0t6
private theorem n8778_0_0j7 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t7
private theorem n8778_0_0j8 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t8
private theorem n8778_0_0j9 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8778_0_0v (by simp) n8778_0_0t9
private theorem n8778_0_0j4 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8778_valid endpointValue8779_valid endpointPass8778_4
private theorem n8778_0_0j10 : SpanFeatureComponent (atomOwner ⟨8778,by decide⟩) 134 (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) (⟨140806859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8778_valid endpointValue8779_valid endpointPass8778_10
theorem atomReplay8778 : Numerics.SpanFeatureBounds (atomOwner ⟨8778,by decide⟩) (atomSpan ⟨8778,by decide⟩) (atomLeft ⟨8778,by decide⟩) (atomRight ⟨8778,by decide⟩) := by
  have hs : atomSpan ⟨8778,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8778,by decide⟩ = (⟨30413878507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8778,by decide⟩ = (⟨140806859,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8778_0_0j0
  · exact n8778_0_0j1
  · exact n8778_0_0j2
  · exact n8778_0_0j3
  · exact n8778_0_0j4
  · exact n8778_0_0j5
  · exact n8778_0_0j6
  · exact n8778_0_0j7
  · exact n8778_0_0j8
  · exact n8778_0_0j9
  · exact n8778_0_0j10
private theorem n8779_0_0j0 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t0
private theorem n8779_0_0j1 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t1
private theorem n8779_0_0j2 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t2
private theorem n8779_0_0j3 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t3
private theorem n8779_0_0j5 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t5
private theorem n8779_0_0j6 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8779_0_0v (fun _ => activeSpan134) n8779_0_0t6
private theorem n8779_0_0j7 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t7
private theorem n8779_0_0j8 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t8
private theorem n8779_0_0j9 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8779_0_0v (by simp) n8779_0_0t9
private theorem n8779_0_0j4 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8779_valid endpointValue8780_valid endpointPass8779_4
private theorem n8779_0_0j10 : SpanFeatureComponent (atomOwner ⟨8779,by decide⟩) 134 (⟨140806859,209715200,by decide,by decide⟩ : ℚ) (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8779_valid endpointValue8780_valid endpointPass8779_10
theorem atomReplay8779 : Numerics.SpanFeatureBounds (atomOwner ⟨8779,by decide⟩) (atomSpan ⟨8779,by decide⟩) (atomLeft ⟨8779,by decide⟩) (atomRight ⟨8779,by decide⟩) := by
  have hs : atomSpan ⟨8779,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8779,by decide⟩ = (⟨140806859,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8779,by decide⟩ = (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8779_0_0j0
  · exact n8779_0_0j1
  · exact n8779_0_0j2
  · exact n8779_0_0j3
  · exact n8779_0_0j4
  · exact n8779_0_0j5
  · exact n8779_0_0j6
  · exact n8779_0_0j7
  · exact n8779_0_0j8
  · exact n8779_0_0j9
  · exact n8779_0_0j10
private theorem n8780_0_0j0 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t0
private theorem n8780_0_0j1 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t1
private theorem n8780_0_0j2 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t2
private theorem n8780_0_0j3 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t3
private theorem n8780_0_0j5 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t5
private theorem n8780_0_0j6 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8780_0_0v (fun _ => activeSpan134) n8780_0_0t6
private theorem n8780_0_0j7 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t7
private theorem n8780_0_0j8 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t8
private theorem n8780_0_0j9 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8780_0_0v (by simp) n8780_0_0t9
private theorem n8780_0_0j4 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8780_valid endpointValue8781_valid endpointPass8780_4
private theorem n8780_0_0j10 : SpanFeatureComponent (atomOwner ⟨8780,by decide⟩) 134 (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) (⟨7425559,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8780_valid endpointValue8781_valid endpointPass8780_10
theorem atomReplay8780 : Numerics.SpanFeatureBounds (atomOwner ⟨8780,by decide⟩) (atomSpan ⟨8780,by decide⟩) (atomLeft ⟨8780,by decide⟩) (atomRight ⟨8780,by decide⟩) := by
  have hs : atomSpan ⟨8780,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8780,by decide⟩ = (⟨6082937053,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8780,by decide⟩ = (⟨7425559,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8780_0_0j0
  · exact n8780_0_0j1
  · exact n8780_0_0j2
  · exact n8780_0_0j3
  · exact n8780_0_0j4
  · exact n8780_0_0j5
  · exact n8780_0_0j6
  · exact n8780_0_0j7
  · exact n8780_0_0j8
  · exact n8780_0_0j9
  · exact n8780_0_0j10
private theorem n8781_0_0j0 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t0
private theorem n8781_0_0j1 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t1
private theorem n8781_0_0j2 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t2
private theorem n8781_0_0j3 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t3
private theorem n8781_0_0j5 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t5
private theorem n8781_0_0j6 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8781_0_0v (fun _ => activeSpan134) n8781_0_0t6
private theorem n8781_0_0j7 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t7
private theorem n8781_0_0j8 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t8
private theorem n8781_0_0j9 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8781_0_0v (by simp) n8781_0_0t9
private theorem n8781_0_0j4 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8781_valid endpointValue8782_valid endpointPass8781_4
private theorem n8781_0_0j10 : SpanFeatureComponent (atomOwner ⟨8781,by decide⟩) 134 (⟨7425559,11059200,by decide,by decide⟩ : ℚ) (⟨225299961,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8781_valid endpointValue8782_valid endpointPass8781_10
theorem atomReplay8781 : Numerics.SpanFeatureBounds (atomOwner ⟨8781,by decide⟩) (atomSpan ⟨8781,by decide⟩) (atomLeft ⟨8781,by decide⟩) (atomRight ⟨8781,by decide⟩) := by
  have hs : atomSpan ⟨8781,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8781,by decide⟩ = (⟨7425559,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8781,by decide⟩ = (⟨225299961,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8781_0_0j0
  · exact n8781_0_0j1
  · exact n8781_0_0j2
  · exact n8781_0_0j3
  · exact n8781_0_0j4
  · exact n8781_0_0j5
  · exact n8781_0_0j6
  · exact n8781_0_0j7
  · exact n8781_0_0j8
  · exact n8781_0_0j9
  · exact n8781_0_0j10
private theorem n8782_0_0j0 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t0
private theorem n8782_0_0j1 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t1
private theorem n8782_0_0j2 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t2
private theorem n8782_0_0j3 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t3
private theorem n8782_0_0j5 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t5
private theorem n8782_0_0j6 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8782_0_0v (fun _ => activeSpan134) n8782_0_0t6
private theorem n8782_0_0j7 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t7
private theorem n8782_0_0j8 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t8
private theorem n8782_0_0j9 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8782_0_0v (by simp) n8782_0_0t9
private theorem n8782_0_0j4 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8782_valid endpointValue8783_valid endpointPass8782_4
private theorem n8782_0_0j10 : SpanFeatureComponent (atomOwner ⟨8782,by decide⟩) 134 (⟨225299961,335544320,by decide,by decide⟩ : ℚ) (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8782_valid endpointValue8783_valid endpointPass8782_10
theorem atomReplay8782 : Numerics.SpanFeatureBounds (atomOwner ⟨8782,by decide⟩) (atomSpan ⟨8782,by decide⟩) (atomLeft ⟨8782,by decide⟩) (atomRight ⟨8782,by decide⟩) := by
  have hs : atomSpan ⟨8782,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8782,by decide⟩ = (⟨225299961,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8782,by decide⟩ = (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8782_0_0j0
  · exact n8782_0_0j1
  · exact n8782_0_0j2
  · exact n8782_0_0j3
  · exact n8782_0_0j4
  · exact n8782_0_0j5
  · exact n8782_0_0j6
  · exact n8782_0_0j7
  · exact n8782_0_0j8
  · exact n8782_0_0j9
  · exact n8782_0_0j10
private theorem n8783_0_0j0 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t0
private theorem n8783_0_0j1 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t1
private theorem n8783_0_0j2 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t2
private theorem n8783_0_0j3 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t3
private theorem n8783_0_0j5 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t5
private theorem n8783_0_0j6 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8783_0_0v (fun _ => activeSpan134) n8783_0_0t6
private theorem n8783_0_0j7 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t7
private theorem n8783_0_0j8 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t8
private theorem n8783_0_0j9 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8783_0_0v (by simp) n8783_0_0t9
private theorem n8783_0_0j4 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8783_valid endpointValue8784_valid endpointPass8783_4
private theorem n8783_0_0j10 : SpanFeatureComponent (atomOwner ⟨8783,by decide⟩) 134 (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8783_valid endpointValue8784_valid endpointPass8783_10
theorem atomReplay8783 : Numerics.SpanFeatureBounds (atomOwner ⟨8783,by decide⟩) (atomSpan ⟨8783,by decide⟩) (atomLeft ⟨8783,by decide⟩) (atomRight ⟨8783,by decide⟩) := by
  have hs : atomSpan ⟨8783,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8783,by decide⟩ = (⟨3801987559,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8783,by decide⟩ = (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8783_0_0j0
  · exact n8783_0_0j1
  · exact n8783_0_0j2
  · exact n8783_0_0j3
  · exact n8783_0_0j4
  · exact n8783_0_0j5
  · exact n8783_0_0j6
  · exact n8783_0_0j7
  · exact n8783_0_0j8
  · exact n8783_0_0j9
  · exact n8783_0_0j10
private theorem n8784_0_0j0 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t0
private theorem n8784_0_0j1 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t1
private theorem n8784_0_0j2 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t2
private theorem n8784_0_0j3 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t3
private theorem n8784_0_0j5 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t5
private theorem n8784_0_0j6 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8784_0_0v (fun _ => activeSpan134) n8784_0_0t6
private theorem n8784_0_0j7 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t7
private theorem n8784_0_0j8 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t8
private theorem n8784_0_0j9 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8784_0_0v (by simp) n8784_0_0t9
private theorem n8784_0_0j4 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8784_valid endpointValue8785_valid endpointPass8784_4
private theorem n8784_0_0j10 : SpanFeatureComponent (atomOwner ⟨8784,by decide⟩) 134 (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) (⟨3520453,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8784_valid endpointValue8785_valid endpointPass8784_10
theorem atomReplay8784 : Numerics.SpanFeatureBounds (atomOwner ⟨8784,by decide⟩) (atomSpan ⟨8784,by decide⟩) (atomLeft ⟨8784,by decide⟩) (atomRight ⟨8784,by decide⟩) := by
  have hs : atomSpan ⟨8784,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8784,by decide⟩ = (⟨30416306869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8784,by decide⟩ = (⟨3520453,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8784_0_0j0
  · exact n8784_0_0j1
  · exact n8784_0_0j2
  · exact n8784_0_0j3
  · exact n8784_0_0j4
  · exact n8784_0_0j5
  · exact n8784_0_0j6
  · exact n8784_0_0j7
  · exact n8784_0_0j8
  · exact n8784_0_0j9
  · exact n8784_0_0j10
private theorem n8785_0_0j0 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t0
private theorem n8785_0_0j1 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t1
private theorem n8785_0_0j2 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t2
private theorem n8785_0_0j3 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t3
private theorem n8785_0_0j5 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t5
private theorem n8785_0_0j6 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8785_0_0v (fun _ => activeSpan134) n8785_0_0t6
private theorem n8785_0_0j7 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t7
private theorem n8785_0_0j8 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t8
private theorem n8785_0_0j9 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8785_0_0v (by simp) n8785_0_0t9
private theorem n8785_0_0j4 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8785_valid endpointValue8786_valid endpointPass8785_4
private theorem n8785_0_0j10 : SpanFeatureComponent (atomOwner ⟨8785,by decide⟩) 134 (⟨3520453,5242880,by decide,by decide⟩ : ℚ) (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8785_valid endpointValue8786_valid endpointPass8785_10
theorem atomReplay8785 : Numerics.SpanFeatureBounds (atomOwner ⟨8785,by decide⟩) (atomSpan ⟨8785,by decide⟩) (atomLeft ⟨8785,by decide⟩) (atomRight ⟨8785,by decide⟩) := by
  have hs : atomSpan ⟨8785,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8785,by decide⟩ = (⟨3520453,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8785,by decide⟩ = (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8785_0_0j0
  · exact n8785_0_0j1
  · exact n8785_0_0j2
  · exact n8785_0_0j3
  · exact n8785_0_0j4
  · exact n8785_0_0j5
  · exact n8785_0_0j6
  · exact n8785_0_0j7
  · exact n8785_0_0j8
  · exact n8785_0_0j9
  · exact n8785_0_0j10
private theorem n8786_0_0j0 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t0
private theorem n8786_0_0j1 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t1
private theorem n8786_0_0j2 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t2
private theorem n8786_0_0j3 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t3
private theorem n8786_0_0j5 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t5
private theorem n8786_0_0j6 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8786_0_0v (fun _ => activeSpan134) n8786_0_0t6
private theorem n8786_0_0j7 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t7
private theorem n8786_0_0j8 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t8
private theorem n8786_0_0j9 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8786_0_0v (by simp) n8786_0_0t9
private theorem n8786_0_0j4 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8786_valid endpointValue8787_valid endpointPass8786_4
private theorem n8786_0_0j10 : SpanFeatureComponent (atomOwner ⟨8786,by decide⟩) 134 (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8786_valid endpointValue8787_valid endpointPass8786_10
theorem atomReplay8786 : Numerics.SpanFeatureBounds (atomOwner ⟨8786,by decide⟩) (atomSpan ⟨8786,by decide⟩) (atomLeft ⟨8786,by decide⟩) (atomRight ⟨8786,by decide⟩) := by
  have hs : atomSpan ⟨8786,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8786,by decide⟩ = (⟨30417121619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8786,by decide⟩ = (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8786_0_0j0
  · exact n8786_0_0j1
  · exact n8786_0_0j2
  · exact n8786_0_0j3
  · exact n8786_0_0j4
  · exact n8786_0_0j5
  · exact n8786_0_0j6
  · exact n8786_0_0j7
  · exact n8786_0_0j8
  · exact n8786_0_0j9
  · exact n8786_0_0j10
private theorem n8787_0_0j0 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t0
private theorem n8787_0_0j1 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t1
private theorem n8787_0_0j2 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t2
private theorem n8787_0_0j3 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t3
private theorem n8787_0_0j5 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t5
private theorem n8787_0_0j6 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8787_0_0v (fun _ => activeSpan134) n8787_0_0t6
private theorem n8787_0_0j7 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t7
private theorem n8787_0_0j8 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t8
private theorem n8787_0_0j9 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8787_0_0v (by simp) n8787_0_0t9
private theorem n8787_0_0j4 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8787_valid endpointValue8788_valid endpointPass8787_4
private theorem n8787_0_0j10 : SpanFeatureComponent (atomOwner ⟨8787,by decide⟩) 134 (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8787_valid endpointValue8788_valid endpointPass8787_10
theorem atomReplay8787 : Numerics.SpanFeatureBounds (atomOwner ⟨8787,by decide⟩) (atomSpan ⟨8787,by decide⟩) (atomLeft ⟨8787,by decide⟩) (atomRight ⟨8787,by decide⟩) := by
  have hs : atomSpan ⟨8787,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8787,by decide⟩ = (⟨760438249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8787,by decide⟩ = (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8787_0_0j0
  · exact n8787_0_0j1
  · exact n8787_0_0j2
  · exact n8787_0_0j3
  · exact n8787_0_0j4
  · exact n8787_0_0j5
  · exact n8787_0_0j6
  · exact n8787_0_0j7
  · exact n8787_0_0j8
  · exact n8787_0_0j9
  · exact n8787_0_0j10
private theorem n8788_0_0j0 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t0
private theorem n8788_0_0j1 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t1
private theorem n8788_0_0j2 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t2
private theorem n8788_0_0j3 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t3
private theorem n8788_0_0j5 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t5
private theorem n8788_0_0j6 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8788_0_0v (fun _ => activeSpan134) n8788_0_0t6
private theorem n8788_0_0j7 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t7
private theorem n8788_0_0j8 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t8
private theorem n8788_0_0j9 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8788_0_0v (by simp) n8788_0_0t9
private theorem n8788_0_0j4 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8788_valid endpointValue8789_valid endpointPass8788_4
private theorem n8788_0_0j10 : SpanFeatureComponent (atomOwner ⟨8788,by decide⟩) 134 (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) (⟨59410837,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8788_valid endpointValue8789_valid endpointPass8788_10
theorem atomReplay8788 : Numerics.SpanFeatureBounds (atomOwner ⟨8788,by decide⟩) (atomSpan ⟨8788,by decide⟩) (atomLeft ⟨8788,by decide⟩) (atomRight ⟨8788,by decide⟩) := by
  have hs : atomSpan ⟨8788,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8788,by decide⟩ = (⟨1126590331,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8788,by decide⟩ = (⟨59410837,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8788_0_0j0
  · exact n8788_0_0j1
  · exact n8788_0_0j2
  · exact n8788_0_0j3
  · exact n8788_0_0j4
  · exact n8788_0_0j5
  · exact n8788_0_0j6
  · exact n8788_0_0j7
  · exact n8788_0_0j8
  · exact n8788_0_0j9
  · exact n8788_0_0j10
private theorem n8789_0_0j0 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t0
private theorem n8789_0_0j1 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t1
private theorem n8789_0_0j2 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t2
private theorem n8789_0_0j3 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t3
private theorem n8789_0_0j5 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t5
private theorem n8789_0_0j6 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8789_0_0v (fun _ => activeSpan134) n8789_0_0t6
private theorem n8789_0_0j7 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t7
private theorem n8789_0_0j8 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t8
private theorem n8789_0_0j9 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8789_0_0v (by simp) n8789_0_0t9
private theorem n8789_0_0j4 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8789_valid endpointValue8790_valid endpointPass8789_4
private theorem n8789_0_0j10 : SpanFeatureComponent (atomOwner ⟨8789,by decide⟩) 134 (⟨59410837,88473600,by decide,by decide⟩ : ℚ) (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8789_valid endpointValue8790_valid endpointPass8789_10
theorem atomReplay8789 : Numerics.SpanFeatureBounds (atomOwner ⟨8789,by decide⟩) (atomSpan ⟨8789,by decide⟩) (atomLeft ⟨8789,by decide⟩) (atomRight ⟨8789,by decide⟩) := by
  have hs : atomSpan ⟨8789,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8789,by decide⟩ = (⟨59410837,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8789,by decide⟩ = (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8789_0_0j0
  · exact n8789_0_0j1
  · exact n8789_0_0j2
  · exact n8789_0_0j3
  · exact n8789_0_0j4
  · exact n8789_0_0j5
  · exact n8789_0_0j6
  · exact n8789_0_0j7
  · exact n8789_0_0j8
  · exact n8789_0_0j9
  · exact n8789_0_0j10
private theorem n8790_0_0j0 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t0
private theorem n8790_0_0j1 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t1
private theorem n8790_0_0j2 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t2
private theorem n8790_0_0j3 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t3
private theorem n8790_0_0j5 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t5
private theorem n8790_0_0j6 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8790_0_0v (fun _ => activeSpan134) n8790_0_0t6
private theorem n8790_0_0j7 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t7
private theorem n8790_0_0j8 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t8
private theorem n8790_0_0j9 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8790_0_0v (by simp) n8790_0_0t9
private theorem n8790_0_0j4 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8790_valid endpointValue8791_valid endpointPass8790_4
private theorem n8790_0_0j10 : SpanFeatureComponent (atomOwner ⟨8790,by decide⟩) 134 (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) (⟨140829489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8790_valid endpointValue8791_valid endpointPass8790_10
theorem atomReplay8790 : Numerics.SpanFeatureBounds (atomOwner ⟨8790,by decide⟩) (atomSpan ⟨8790,by decide⟩) (atomLeft ⟨8790,by decide⟩) (atomRight ⟨8790,by decide⟩) := by
  have hs : atomSpan ⟨8790,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8790,by decide⟩ = (⟨1216750351,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8790,by decide⟩ = (⟨140829489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8790_0_0j0
  · exact n8790_0_0j1
  · exact n8790_0_0j2
  · exact n8790_0_0j3
  · exact n8790_0_0j4
  · exact n8790_0_0j5
  · exact n8790_0_0j6
  · exact n8790_0_0j7
  · exact n8790_0_0j8
  · exact n8790_0_0j9
  · exact n8790_0_0j10
private theorem n8791_0_0j0 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t0
private theorem n8791_0_0j1 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t1
private theorem n8791_0_0j2 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t2
private theorem n8791_0_0j3 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t3
private theorem n8791_0_0j5 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t5
private theorem n8791_0_0j6 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8791_0_0v (fun _ => activeSpan134) n8791_0_0t6
private theorem n8791_0_0j7 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t7
private theorem n8791_0_0j8 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t8
private theorem n8791_0_0j9 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8791_0_0v (by simp) n8791_0_0t9
private theorem n8791_0_0j4 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8791_valid endpointValue8792_valid endpointPass8791_4
private theorem n8791_0_0j10 : SpanFeatureComponent (atomOwner ⟨8791,by decide⟩) 134 (⟨140829489,209715200,by decide,by decide⟩ : ℚ) (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8791_valid endpointValue8792_valid endpointPass8791_10
theorem atomReplay8791 : Numerics.SpanFeatureBounds (atomOwner ⟨8791,by decide⟩) (atomSpan ⟨8791,by decide⟩) (atomLeft ⟨8791,by decide⟩) (atomRight ⟨8791,by decide⟩) := by
  have hs : atomSpan ⟨8791,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8791,by decide⟩ = (⟨140829489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8791,by decide⟩ = (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8791_0_0j0
  · exact n8791_0_0j1
  · exact n8791_0_0j2
  · exact n8791_0_0j3
  · exact n8791_0_0j4
  · exact n8791_0_0j5
  · exact n8791_0_0j6
  · exact n8791_0_0j7
  · exact n8791_0_0j8
  · exact n8791_0_0j9
  · exact n8791_0_0j10
private theorem n8792_0_0j0 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t0
private theorem n8792_0_0j1 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t1
private theorem n8792_0_0j2 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t2
private theorem n8792_0_0j3 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t3
private theorem n8792_0_0j5 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t5
private theorem n8792_0_0j6 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8792_0_0v (fun _ => activeSpan134) n8792_0_0t6
private theorem n8792_0_0j7 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t7
private theorem n8792_0_0j8 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t8
private theorem n8792_0_0j9 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8792_0_0v (by simp) n8792_0_0t9
private theorem n8792_0_0j4 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8792_valid endpointValue8793_valid endpointPass8792_4
private theorem n8792_0_0j10 : SpanFeatureComponent (atomOwner ⟨8792,by decide⟩) 134 (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) (⟨475312393,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8792_valid endpointValue8793_valid endpointPass8792_10
theorem atomReplay8792 : Numerics.SpanFeatureBounds (atomOwner ⟨8792,by decide⟩) (atomSpan ⟨8792,by decide⟩) (atomLeft ⟨8792,by decide⟩) (atomRight ⟨8792,by decide⟩) := by
  have hs : atomSpan ⟨8792,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8792,by decide⟩ = (⟨6083916217,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8792,by decide⟩ = (⟨475312393,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8792_0_0j0
  · exact n8792_0_0j1
  · exact n8792_0_0j2
  · exact n8792_0_0j3
  · exact n8792_0_0j4
  · exact n8792_0_0j5
  · exact n8792_0_0j6
  · exact n8792_0_0j7
  · exact n8792_0_0j8
  · exact n8792_0_0j9
  · exact n8792_0_0j10
private theorem n8793_0_0j0 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t0
private theorem n8793_0_0j1 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t1
private theorem n8793_0_0j2 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t2
private theorem n8793_0_0j3 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t3
private theorem n8793_0_0j5 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t5
private theorem n8793_0_0j6 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8793_0_0v (fun _ => activeSpan134) n8793_0_0t6
private theorem n8793_0_0j7 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t7
private theorem n8793_0_0j8 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t8
private theorem n8793_0_0j9 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8793_0_0v (by simp) n8793_0_0t9
private theorem n8793_0_0j4 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8793_valid endpointValue8794_valid endpointPass8793_4
private theorem n8793_0_0j10 : SpanFeatureComponent (atomOwner ⟨8793,by decide⟩) 134 (⟨475312393,707788800,by decide,by decide⟩ : ℚ) (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8793_valid endpointValue8794_valid endpointPass8793_10
theorem atomReplay8793 : Numerics.SpanFeatureBounds (atomOwner ⟨8793,by decide⟩) (atomSpan ⟨8793,by decide⟩) (atomLeft ⟨8793,by decide⟩) (atomRight ⟨8793,by decide⟩) := by
  have hs : atomSpan ⟨8793,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8793,by decide⟩ = (⟨475312393,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8793,by decide⟩ = (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8793_0_0j0
  · exact n8793_0_0j1
  · exact n8793_0_0j2
  · exact n8793_0_0j3
  · exact n8793_0_0j4
  · exact n8793_0_0j5
  · exact n8793_0_0j6
  · exact n8793_0_0j7
  · exact n8793_0_0j8
  · exact n8793_0_0j9
  · exact n8793_0_0j10
private theorem n8794_0_0j0 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t0
private theorem n8794_0_0j1 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t1
private theorem n8794_0_0j2 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t2
private theorem n8794_0_0j3 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t3
private theorem n8794_0_0j5 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t5
private theorem n8794_0_0j6 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8794_0_0v (fun _ => activeSpan134) n8794_0_0t6
private theorem n8794_0_0j7 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t7
private theorem n8794_0_0j8 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t8
private theorem n8794_0_0j9 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8794_0_0v (by simp) n8794_0_0t9
private theorem n8794_0_0j4 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8794_valid endpointValue8795_valid endpointPass8794_4
private theorem n8794_0_0j10 : SpanFeatureComponent (atomOwner ⟨8794,by decide⟩) 134 (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8794_valid endpointValue8795_valid endpointPass8794_10
theorem atomReplay8794 : Numerics.SpanFeatureBounds (atomOwner ⟨8794,by decide⟩) (atomSpan ⟨8794,by decide⟩) (atomLeft ⟨8794,by decide⟩) (atomRight ⟨8794,by decide⟩) := by
  have hs : atomSpan ⟨8794,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8794,by decide⟩ = (⟨1126681697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8794,by decide⟩ = (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8794_0_0j0
  · exact n8794_0_0j1
  · exact n8794_0_0j2
  · exact n8794_0_0j3
  · exact n8794_0_0j4
  · exact n8794_0_0j5
  · exact n8794_0_0j6
  · exact n8794_0_0j7
  · exact n8794_0_0j8
  · exact n8794_0_0j9
  · exact n8794_0_0j10
private theorem n8795_0_0j0 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t0
private theorem n8795_0_0j1 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t1
private theorem n8795_0_0j2 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t2
private theorem n8795_0_0j3 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t3
private theorem n8795_0_0j5 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t5
private theorem n8795_0_0j6 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8795_0_0v (fun _ => activeSpan134) n8795_0_0t6
private theorem n8795_0_0j7 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t7
private theorem n8795_0_0j8 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t8
private theorem n8795_0_0j9 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8795_0_0v (by simp) n8795_0_0t9
private theorem n8795_0_0j4 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8795_valid endpointValue8796_valid endpointPass8795_4
private theorem n8795_0_0j10 : SpanFeatureComponent (atomOwner ⟨8795,by decide⟩) 134 (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8795_valid endpointValue8796_valid endpointPass8795_10
theorem atomReplay8795 : Numerics.SpanFeatureBounds (atomOwner ⟨8795,by decide⟩) (atomSpan ⟨8795,by decide⟩) (atomLeft ⟨8795,by decide⟩) (atomRight ⟨8795,by decide⟩) := by
  have hs : atomSpan ⟨8795,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8795,by decide⟩ = (⟨760520477,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8795,by decide⟩ = (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8795_0_0j0
  · exact n8795_0_0j1
  · exact n8795_0_0j2
  · exact n8795_0_0j3
  · exact n8795_0_0j4
  · exact n8795_0_0j5
  · exact n8795_0_0j6
  · exact n8795_0_0j7
  · exact n8795_0_0j8
  · exact n8795_0_0j9
  · exact n8795_0_0j10
private theorem n8796_0_0j0 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t0
private theorem n8796_0_0j1 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t1
private theorem n8796_0_0j2 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t2
private theorem n8796_0_0j3 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t3
private theorem n8796_0_0j5 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t5
private theorem n8796_0_0j6 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8796_0_0v (fun _ => activeSpan134) n8796_0_0t6
private theorem n8796_0_0j7 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t7
private theorem n8796_0_0j8 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t8
private theorem n8796_0_0j9 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8796_0_0v (by simp) n8796_0_0t9
private theorem n8796_0_0j4 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8796_valid endpointValue8797_valid endpointPass8796_4
private theorem n8796_0_0j10 : SpanFeatureComponent (atomOwner ⟨8796,by decide⟩) 134 (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) (⟨6877,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8796_valid endpointValue8797_valid endpointPass8796_10
theorem atomReplay8796 : Numerics.SpanFeatureBounds (atomOwner ⟨8796,by decide⟩) (atomSpan ⟨8796,by decide⟩) (atomLeft ⟨8796,by decide⟩) (atomRight ⟨8796,by decide⟩) := by
  have hs : atomSpan ⟨8796,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8796,by decide⟩ = (⟨30421232929,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8796,by decide⟩ = (⟨6877,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8796_0_0j0
  · exact n8796_0_0j1
  · exact n8796_0_0j2
  · exact n8796_0_0j3
  · exact n8796_0_0j4
  · exact n8796_0_0j5
  · exact n8796_0_0j6
  · exact n8796_0_0j7
  · exact n8796_0_0j8
  · exact n8796_0_0j9
  · exact n8796_0_0j10
private theorem n8797_0_0j0 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t0
private theorem n8797_0_0j1 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t1
private theorem n8797_0_0j2 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t2
private theorem n8797_0_0j3 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t3
private theorem n8797_0_0j5 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t5
private theorem n8797_0_0j6 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8797_0_0v (fun _ => activeSpan134) n8797_0_0t6
private theorem n8797_0_0j7 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t7
private theorem n8797_0_0j8 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t8
private theorem n8797_0_0j9 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8797_0_0v (by simp) n8797_0_0t9
private theorem n8797_0_0j4 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8797_valid endpointValue8798_valid endpointPass8797_4
private theorem n8797_0_0j10 : SpanFeatureComponent (atomOwner ⟨8797,by decide⟩) 134 (⟨6877,10240,by decide,by decide⟩ : ℚ) (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8797_valid endpointValue8798_valid endpointPass8797_10
theorem atomReplay8797 : Numerics.SpanFeatureBounds (atomOwner ⟨8797,by decide⟩) (atomSpan ⟨8797,by decide⟩) (atomLeft ⟨8797,by decide⟩) (atomRight ⟨8797,by decide⟩) := by
  have hs : atomSpan ⟨8797,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8797,by decide⟩ = (⟨6877,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8797,by decide⟩ = (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8797_0_0j0
  · exact n8797_0_0j1
  · exact n8797_0_0j2
  · exact n8797_0_0j3
  · exact n8797_0_0j4
  · exact n8797_0_0j5
  · exact n8797_0_0j6
  · exact n8797_0_0j7
  · exact n8797_0_0j8
  · exact n8797_0_0j9
  · exact n8797_0_0j10
private theorem n8798_0_0j0 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t0
private theorem n8798_0_0j1 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t1
private theorem n8798_0_0j2 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t2
private theorem n8798_0_0j3 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t3
private theorem n8798_0_0j5 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t5
private theorem n8798_0_0j6 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8798_0_0v (fun _ => activeSpan134) n8798_0_0t6
private theorem n8798_0_0j7 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t7
private theorem n8798_0_0j8 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t8
private theorem n8798_0_0j9 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8798_0_0v (by simp) n8798_0_0t9
private theorem n8798_0_0j4 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8798_valid endpointValue8799_valid endpointPass8798_4
private theorem n8798_0_0j10 : SpanFeatureComponent (atomOwner ⟨8798,by decide⟩) 134 (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8798_valid endpointValue8799_valid endpointPass8798_10
theorem atomReplay8798 : Numerics.SpanFeatureBounds (atomOwner ⟨8798,by decide⟩) (atomSpan ⟨8798,by decide⟩) (atomLeft ⟨8798,by decide⟩) (atomRight ⟨8798,by decide⟩) := by
  have hs : atomSpan ⟨8798,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8798,by decide⟩ = (⟨30422062367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8798,by decide⟩ = (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8798_0_0j0
  · exact n8798_0_0j1
  · exact n8798_0_0j2
  · exact n8798_0_0j3
  · exact n8798_0_0j4
  · exact n8798_0_0j5
  · exact n8798_0_0j6
  · exact n8798_0_0j7
  · exact n8798_0_0j8
  · exact n8798_0_0j9
  · exact n8798_0_0j10
private theorem n8799_0_0j0 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t0
private theorem n8799_0_0j1 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t1
private theorem n8799_0_0j2 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t2
private theorem n8799_0_0j3 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t3
private theorem n8799_0_0j5 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t5
private theorem n8799_0_0j6 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8799_0_0v (fun _ => activeSpan134) n8799_0_0t6
private theorem n8799_0_0j7 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t7
private theorem n8799_0_0j8 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t8
private theorem n8799_0_0j9 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8799_0_0v (by simp) n8799_0_0t9
private theorem n8799_0_0j4 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8799_valid endpointValue8800_valid endpointPass8799_4
private theorem n8799_0_0j10 : SpanFeatureComponent (atomOwner ⟨8799,by decide⟩) 134 (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) (⟨225354771,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8799_valid endpointValue8800_valid endpointPass8799_10
theorem atomReplay8799 : Numerics.SpanFeatureBounds (atomOwner ⟨8799,by decide⟩) (atomSpan ⟨8799,by decide⟩) (atomLeft ⟨8799,by decide⟩) (atomRight ⟨8799,by decide⟩) := by
  have hs : atomSpan ⟨8799,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8799,by decide⟩ = (⟨3802809743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8799,by decide⟩ = (⟨225354771,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8799_0_0j0
  · exact n8799_0_0j1
  · exact n8799_0_0j2
  · exact n8799_0_0j3
  · exact n8799_0_0j4
  · exact n8799_0_0j5
  · exact n8799_0_0j6
  · exact n8799_0_0j7
  · exact n8799_0_0j8
  · exact n8799_0_0j9
  · exact n8799_0_0j10

theorem replayPart274 : CoversIndices AtomReplayed 8768 8800 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8768 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8768
  · intro h
    exact atomReplay8769
  · intro h
    exact atomReplay8770
  · intro h
    exact atomReplay8771
  · intro h
    exact atomReplay8772
  · intro h
    exact atomReplay8773
  · intro h
    exact atomReplay8774
  · intro h
    exact atomReplay8775
  · intro h
    exact atomReplay8776
  · intro h
    exact atomReplay8777
  · intro h
    exact atomReplay8778
  · intro h
    exact atomReplay8779
  · intro h
    exact atomReplay8780
  · intro h
    exact atomReplay8781
  · intro h
    exact atomReplay8782
  · intro h
    exact atomReplay8783
  · intro h
    exact atomReplay8784
  · intro h
    exact atomReplay8785
  · intro h
    exact atomReplay8786
  · intro h
    exact atomReplay8787
  · intro h
    exact atomReplay8788
  · intro h
    exact atomReplay8789
  · intro h
    exact atomReplay8790
  · intro h
    exact atomReplay8791
  · intro h
    exact atomReplay8792
  · intro h
    exact atomReplay8793
  · intro h
    exact atomReplay8794
  · intro h
    exact atomReplay8795
  · intro h
    exact atomReplay8796
  · intro h
    exact atomReplay8797
  · intro h
    exact atomReplay8798
  · intro h
    exact atomReplay8799
end Frankl.CertificateFeature
