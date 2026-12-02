import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part143
import Frankl.CertificateFeatureReplay.Part141
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4576_0_0j0 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t0
private theorem n4576_0_0j1 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t1
private theorem n4576_0_0j2 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t2
private theorem n4576_0_0j3 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t3
private theorem n4576_0_0j5 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t5
private theorem n4576_0_0j6 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4576_0_0v (fun _ => activeSpan127) n4576_0_0t6
private theorem n4576_0_0j7 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t7
private theorem n4576_0_0j8 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t8
private theorem n4576_0_0j9 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4576_0_0v (by simp) n4576_0_0t9
private theorem n4576_0_0j4 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4576_valid endpointValue4577_valid endpointPass4576_4
private theorem n4576_0_0j10 : SpanFeatureComponent (atomOwner ⟨4576,by decide⟩) 127 (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4576_valid endpointValue4577_valid endpointPass4576_10
theorem atomReplay4576 : Numerics.SpanFeatureBounds (atomOwner ⟨4576,by decide⟩) (atomSpan ⟨4576,by decide⟩) (atomLeft ⟨4576,by decide⟩) (atomRight ⟨4576,by decide⟩) := by
  have hs : atomSpan ⟨4576,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4576,by decide⟩ = (⟨3609612289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4576,by decide⟩ = (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4576_0_0j0
  · exact n4576_0_0j1
  · exact n4576_0_0j2
  · exact n4576_0_0j3
  · exact n4576_0_0j4
  · exact n4576_0_0j5
  · exact n4576_0_0j6
  · exact n4576_0_0j7
  · exact n4576_0_0j8
  · exact n4576_0_0j9
  · exact n4576_0_0j10
private theorem n4577_0_0j0 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t0
private theorem n4577_0_0j1 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t1
private theorem n4577_0_0j2 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t2
private theorem n4577_0_0j3 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t3
private theorem n4577_0_0j5 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t5
private theorem n4577_0_0j6 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4577_0_0v (fun _ => activeSpan127) n4577_0_0t6
private theorem n4577_0_0j7 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t7
private theorem n4577_0_0j8 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t8
private theorem n4577_0_0j9 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4577_0_0v (by simp) n4577_0_0t9
private theorem n4577_0_0j4 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4577_valid endpointValue4578_valid endpointPass4577_4
private theorem n4577_0_0j10 : SpanFeatureComponent (atomOwner ⟨4577,by decide⟩) 127 (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) (⟨51,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4577_valid endpointValue4578_valid endpointPass4577_10
theorem atomReplay4577 : Numerics.SpanFeatureBounds (atomOwner ⟨4577,by decide⟩) (atomSpan ⟨4577,by decide⟩) (atomLeft ⟨4577,by decide⟩) (atomRight ⟨4577,by decide⟩) := by
  have hs : atomSpan ⟨4577,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4577,by decide⟩ = (⟨28877340673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4577,by decide⟩ = (⟨51,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4577_0_0j0
  · exact n4577_0_0j1
  · exact n4577_0_0j2
  · exact n4577_0_0j3
  · exact n4577_0_0j4
  · exact n4577_0_0j5
  · exact n4577_0_0j6
  · exact n4577_0_0j7
  · exact n4577_0_0j8
  · exact n4577_0_0j9
  · exact n4577_0_0j10
private theorem n4578_0_0j0 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t0
private theorem n4578_0_0j1 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t1
private theorem n4578_0_0j2 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t2
private theorem n4578_0_0j3 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t3
private theorem n4578_0_0j5 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t5
private theorem n4578_0_0j6 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4578_0_0v (fun _ => activeSpan127) n4578_0_0t6
private theorem n4578_0_0j7 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t7
private theorem n4578_0_0j8 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t8
private theorem n4578_0_0j9 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4578_0_0v (by simp) n4578_0_0t9
private theorem n4578_0_0j4 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4578_valid endpointValue4579_valid endpointPass4578_4
private theorem n4578_0_0j10 : SpanFeatureComponent (atomOwner ⟨4578,by decide⟩) 127 (⟨51,80,by decide,by decide⟩ : ℚ) (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4578_valid endpointValue4579_valid endpointPass4578_10
theorem atomReplay4578 : Numerics.SpanFeatureBounds (atomOwner ⟨4578,by decide⟩) (atomSpan ⟨4578,by decide⟩) (atomLeft ⟨4578,by decide⟩) (atomRight ⟨4578,by decide⟩) := by
  have hs : atomSpan ⟨4578,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4578,by decide⟩ = (⟨51,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4578,by decide⟩ = (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4578_0_0j0
  · exact n4578_0_0j1
  · exact n4578_0_0j2
  · exact n4578_0_0j3
  · exact n4578_0_0j4
  · exact n4578_0_0j5
  · exact n4578_0_0j6
  · exact n4578_0_0j7
  · exact n4578_0_0j8
  · exact n4578_0_0j9
  · exact n4578_0_0j10
private theorem n4579_0_0j0 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t0
private theorem n4579_0_0j1 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t1
private theorem n4579_0_0j2 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t2
private theorem n4579_0_0j3 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t3
private theorem n4579_0_0j5 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t5
private theorem n4579_0_0j6 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4579_0_0v (fun _ => activeSpan127) n4579_0_0t6
private theorem n4579_0_0j7 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t7
private theorem n4579_0_0j8 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t8
private theorem n4579_0_0j9 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4579_0_0v (by simp) n4579_0_0t9
private theorem n4579_0_0j4 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4579_valid endpointValue4580_valid endpointPass4579_4
private theorem n4579_0_0j10 : SpanFeatureComponent (atomOwner ⟨4579,by decide⟩) 127 (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4579_valid endpointValue4580_valid endpointPass4579_10
theorem atomReplay4579 : Numerics.SpanFeatureBounds (atomOwner ⟨4579,by decide⟩) (atomSpan ⟨4579,by decide⟩) (atomLeft ⟨4579,by decide⟩) (atomRight ⟨4579,by decide⟩) := by
  have hs : atomSpan ⟨4579,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4579,by decide⟩ = (⟨28878225407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4579,by decide⟩ = (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4579_0_0j0
  · exact n4579_0_0j1
  · exact n4579_0_0j2
  · exact n4579_0_0j3
  · exact n4579_0_0j4
  · exact n4579_0_0j5
  · exact n4579_0_0j6
  · exact n4579_0_0j7
  · exact n4579_0_0j8
  · exact n4579_0_0j9
  · exact n4579_0_0j10
private theorem n4580_0_0j0 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t0
private theorem n4580_0_0j1 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t1
private theorem n4580_0_0j2 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t2
private theorem n4580_0_0j3 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t3
private theorem n4580_0_0j5 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t5
private theorem n4580_0_0j6 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4580_0_0v (fun _ => activeSpan127) n4580_0_0t6
private theorem n4580_0_0j7 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t7
private theorem n4580_0_0j8 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t8
private theorem n4580_0_0j9 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4580_0_0v (by simp) n4580_0_0t9
private theorem n4580_0_0j4 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4580_valid endpointValue4581_valid endpointPass4580_4
private theorem n4580_0_0j10 : SpanFeatureComponent (atomOwner ⟨4580,by decide⟩) 127 (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4580_valid endpointValue4581_valid endpointPass4580_10
theorem atomReplay4580 : Numerics.SpanFeatureBounds (atomOwner ⟨4580,by decide⟩) (atomSpan ⟨4580,by decide⟩) (atomLeft ⟨4580,by decide⟩) (atomRight ⟨4580,by decide⟩) := by
  have hs : atomSpan ⟨4580,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4580,by decide⟩ = (⟨3609833471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4580,by decide⟩ = (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4580_0_0j0
  · exact n4580_0_0j1
  · exact n4580_0_0j2
  · exact n4580_0_0j3
  · exact n4580_0_0j4
  · exact n4580_0_0j5
  · exact n4580_0_0j6
  · exact n4580_0_0j7
  · exact n4580_0_0j8
  · exact n4580_0_0j9
  · exact n4580_0_0j10
private theorem n4581_0_0j0 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t0
private theorem n4581_0_0j1 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t1
private theorem n4581_0_0j2 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t2
private theorem n4581_0_0j3 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t3
private theorem n4581_0_0j5 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t5
private theorem n4581_0_0j6 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4581_0_0v (fun _ => activeSpan127) n4581_0_0t6
private theorem n4581_0_0j7 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t7
private theorem n4581_0_0j8 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t8
private theorem n4581_0_0j9 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4581_0_0v (by simp) n4581_0_0t9
private theorem n4581_0_0j4 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4581_valid endpointValue4582_valid endpointPass4581_4
private theorem n4581_0_0j10 : SpanFeatureComponent (atomOwner ⟨4581,by decide⟩) 127 (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) (⟨451243007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4581_valid endpointValue4582_valid endpointPass4581_10
theorem atomReplay4581 : Numerics.SpanFeatureBounds (atomOwner ⟨4581,by decide⟩) (atomSpan ⟨4581,by decide⟩) (atomLeft ⟨4581,by decide⟩) (atomRight ⟨4581,by decide⟩) := by
  have hs : atomSpan ⟨4581,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4581,by decide⟩ = (⟨1069596671,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4581,by decide⟩ = (⟨451243007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4581_0_0j0
  · exact n4581_0_0j1
  · exact n4581_0_0j2
  · exact n4581_0_0j3
  · exact n4581_0_0j4
  · exact n4581_0_0j5
  · exact n4581_0_0j6
  · exact n4581_0_0j7
  · exact n4581_0_0j8
  · exact n4581_0_0j9
  · exact n4581_0_0j10
private theorem n4582_0_0j0 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t0
private theorem n4582_0_0j1 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t1
private theorem n4582_0_0j2 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t2
private theorem n4582_0_0j3 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t3
private theorem n4582_0_0j5 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t5
private theorem n4582_0_0j6 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4582_0_0v (fun _ => activeSpan127) n4582_0_0t6
private theorem n4582_0_0j7 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t7
private theorem n4582_0_0j8 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t8
private theorem n4582_0_0j9 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4582_0_0v (by simp) n4582_0_0t9
private theorem n4582_0_0j4 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4582_valid endpointValue4583_valid endpointPass4582_4
private theorem n4582_0_0j10 : SpanFeatureComponent (atomOwner ⟨4582,by decide⟩) 127 (⟨451243007,707788800,by decide,by decide⟩ : ℚ) (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4582_valid endpointValue4583_valid endpointPass4582_10
theorem atomReplay4582 : Numerics.SpanFeatureBounds (atomOwner ⟨4582,by decide⟩) (atomSpan ⟨4582,by decide⟩) (atomLeft ⟨4582,by decide⟩) (atomRight ⟨4582,by decide⟩) := by
  have hs : atomSpan ⟨4582,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4582,by decide⟩ = (⟨451243007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4582,by decide⟩ = (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4582_0_0j0
  · exact n4582_0_0j1
  · exact n4582_0_0j2
  · exact n4582_0_0j3
  · exact n4582_0_0j4
  · exact n4582_0_0j5
  · exact n4582_0_0j6
  · exact n4582_0_0j7
  · exact n4582_0_0j8
  · exact n4582_0_0j9
  · exact n4582_0_0j10
private theorem n4583_0_0j0 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t0
private theorem n4583_0_0j1 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t1
private theorem n4583_0_0j2 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t2
private theorem n4583_0_0j3 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t3
private theorem n4583_0_0j5 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t5
private theorem n4583_0_0j6 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4583_0_0v (fun _ => activeSpan127) n4583_0_0t6
private theorem n4583_0_0j7 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t7
private theorem n4583_0_0j8 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t8
private theorem n4583_0_0j9 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4583_0_0v (by simp) n4583_0_0t9
private theorem n4583_0_0j4 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4583_valid endpointValue4584_valid endpointPass4583_4
private theorem n4583_0_0j10 : SpanFeatureComponent (atomOwner ⟨4583,by decide⟩) 127 (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) (⟨133705727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4583_valid endpointValue4584_valid endpointPass4583_10
theorem atomReplay4583 : Numerics.SpanFeatureBounds (atomOwner ⟨4583,by decide⟩) (atomSpan ⟨4583,by decide⟩) (atomLeft ⟨4583,by decide⟩) (atomRight ⟨4583,by decide⟩) := by
  have hs : atomSpan ⟨4583,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4583,by decide⟩ = (⟨5775998951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4583,by decide⟩ = (⟨133705727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4583_0_0j0
  · exact n4583_0_0j1
  · exact n4583_0_0j2
  · exact n4583_0_0j3
  · exact n4583_0_0j4
  · exact n4583_0_0j5
  · exact n4583_0_0j6
  · exact n4583_0_0j7
  · exact n4583_0_0j8
  · exact n4583_0_0j9
  · exact n4583_0_0j10
private theorem n4584_0_0j0 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t0
private theorem n4584_0_0j1 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t1
private theorem n4584_0_0j2 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t2
private theorem n4584_0_0j3 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t3
private theorem n4584_0_0j5 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t5
private theorem n4584_0_0j6 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4584_0_0v (fun _ => activeSpan127) n4584_0_0t6
private theorem n4584_0_0j7 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t7
private theorem n4584_0_0j8 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t8
private theorem n4584_0_0j9 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4584_0_0v (by simp) n4584_0_0t9
private theorem n4584_0_0j4 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4584_valid endpointValue4585_valid endpointPass4584_4
private theorem n4584_0_0j10 : SpanFeatureComponent (atomOwner ⟨4584,by decide⟩) 127 (⟨133705727,209715200,by decide,by decide⟩ : ℚ) (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4584_valid endpointValue4585_valid endpointPass4584_10
theorem atomReplay4584 : Numerics.SpanFeatureBounds (atomOwner ⟨4584,by decide⟩) (atomSpan ⟨4584,by decide⟩) (atomLeft ⟨4584,by decide⟩) (atomRight ⟨4584,by decide⟩) := by
  have hs : atomSpan ⟨4584,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4584,by decide⟩ = (⟨133705727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4584,by decide⟩ = (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4584_0_0j0
  · exact n4584_0_0j1
  · exact n4584_0_0j2
  · exact n4584_0_0j3
  · exact n4584_0_0j4
  · exact n4584_0_0j5
  · exact n4584_0_0j6
  · exact n4584_0_0j7
  · exact n4584_0_0j8
  · exact n4584_0_0j9
  · exact n4584_0_0j10
private theorem n4585_0_0j0 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t0
private theorem n4585_0_0j1 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t1
private theorem n4585_0_0j2 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t2
private theorem n4585_0_0j3 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t3
private theorem n4585_0_0j5 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t5
private theorem n4585_0_0j6 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4585_0_0v (fun _ => activeSpan127) n4585_0_0t6
private theorem n4585_0_0j7 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t7
private theorem n4585_0_0j8 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t8
private theorem n4585_0_0j9 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4585_0_0v (by simp) n4585_0_0t9
private theorem n4585_0_0j4 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4585_valid endpointValue4586_valid endpointPass4585_4
private theorem n4585_0_0j10 : SpanFeatureComponent (atomOwner ⟨4585,by decide⟩) 127 (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) (⟨56408831,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4585_valid endpointValue4586_valid endpointPass4585_10
theorem atomReplay4585 : Numerics.SpanFeatureBounds (atomOwner ⟨4585,by decide⟩) (atomSpan ⟨4585,by decide⟩) (atomLeft ⟨4585,by decide⟩) (atomRight ⟨4585,by decide⟩) := by
  have hs : atomSpan ⟨4585,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4585,by decide⟩ = (⟨28880879273,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4585,by decide⟩ = (⟨56408831,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4585_0_0j0
  · exact n4585_0_0j1
  · exact n4585_0_0j2
  · exact n4585_0_0j3
  · exact n4585_0_0j4
  · exact n4585_0_0j5
  · exact n4585_0_0j6
  · exact n4585_0_0j7
  · exact n4585_0_0j8
  · exact n4585_0_0j9
  · exact n4585_0_0j10
private theorem n4586_0_0j0 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t0
private theorem n4586_0_0j1 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t1
private theorem n4586_0_0j2 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t2
private theorem n4586_0_0j3 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t3
private theorem n4586_0_0j5 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t5
private theorem n4586_0_0j6 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4586_0_0v (fun _ => activeSpan127) n4586_0_0t6
private theorem n4586_0_0j7 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t7
private theorem n4586_0_0j8 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t8
private theorem n4586_0_0j9 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4586_0_0v (by simp) n4586_0_0t9
private theorem n4586_0_0j4 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4586_valid endpointValue4587_valid endpointPass4586_4
private theorem n4586_0_0j10 : SpanFeatureComponent (atomOwner ⟨4586,by decide⟩) 127 (⟨56408831,88473600,by decide,by decide⟩ : ℚ) (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4586_valid endpointValue4587_valid endpointPass4586_10
theorem atomReplay4586 : Numerics.SpanFeatureBounds (atomOwner ⟨4586,by decide⟩) (atomSpan ⟨4586,by decide⟩) (atomLeft ⟨4586,by decide⟩) (atomRight ⟨4586,by decide⟩) := by
  have hs : atomSpan ⟨4586,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4586,by decide⟩ = (⟨56408831,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4586,by decide⟩ = (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4586_0_0j0
  · exact n4586_0_0j1
  · exact n4586_0_0j2
  · exact n4586_0_0j3
  · exact n4586_0_0j4
  · exact n4586_0_0j5
  · exact n4586_0_0j6
  · exact n4586_0_0j7
  · exact n4586_0_0j8
  · exact n4586_0_0j9
  · exact n4586_0_0j10
private theorem n4587_0_0j0 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t0
private theorem n4587_0_0j1 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t1
private theorem n4587_0_0j2 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t2
private theorem n4587_0_0j3 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t3
private theorem n4587_0_0j5 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t5
private theorem n4587_0_0j6 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4587_0_0v (fun _ => activeSpan127) n4587_0_0t6
private theorem n4587_0_0j7 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t7
private theorem n4587_0_0j8 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t8
private theorem n4587_0_0j9 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4587_0_0v (by simp) n4587_0_0t9
private theorem n4587_0_0j4 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4587_valid endpointValue4588_valid endpointPass4587_4
private theorem n4587_0_0j10 : SpanFeatureComponent (atomOwner ⟨4587,by decide⟩) 127 (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4587_valid endpointValue4588_valid endpointPass4587_10
theorem atomReplay4587 : Numerics.SpanFeatureBounds (atomOwner ⟨4587,by decide⟩) (atomSpan ⟨4587,by decide⟩) (atomLeft ⟨4587,by decide⟩) (atomRight ⟨4587,by decide⟩) := by
  have hs : atomSpan ⟨4587,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4587,by decide⟩ = (⟨1069694949,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4587,by decide⟩ = (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4587_0_0j0
  · exact n4587_0_0j1
  · exact n4587_0_0j2
  · exact n4587_0_0j3
  · exact n4587_0_0j4
  · exact n4587_0_0j5
  · exact n4587_0_0j6
  · exact n4587_0_0j7
  · exact n4587_0_0j8
  · exact n4587_0_0j9
  · exact n4587_0_0j10
private theorem n4588_0_0j0 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t0
private theorem n4588_0_0j1 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t1
private theorem n4588_0_0j2 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t2
private theorem n4588_0_0j3 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t3
private theorem n4588_0_0j5 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t5
private theorem n4588_0_0j6 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4588_0_0v (fun _ => activeSpan127) n4588_0_0t6
private theorem n4588_0_0j7 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t7
private theorem n4588_0_0j8 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t8
private theorem n4588_0_0j9 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4588_0_0v (by simp) n4588_0_0t9
private theorem n4588_0_0j4 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4588_valid endpointValue4589_valid endpointPass4588_4
private theorem n4588_0_0j10 : SpanFeatureComponent (atomOwner ⟨4588,by decide⟩) 127 (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4588_valid endpointValue4589_valid endpointPass4588_10
theorem atomReplay4588 : Numerics.SpanFeatureBounds (atomOwner ⟨4588,by decide⟩) (atomSpan ⟨4588,by decide⟩) (atomLeft ⟨4588,by decide⟩) (atomRight ⟨4588,by decide⟩) := by
  have hs : atomSpan ⟨4588,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4588,by decide⟩ = (⟨722055143,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4588,by decide⟩ = (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4588_0_0j0
  · exact n4588_0_0j1
  · exact n4588_0_0j2
  · exact n4588_0_0j3
  · exact n4588_0_0j4
  · exact n4588_0_0j5
  · exact n4588_0_0j6
  · exact n4588_0_0j7
  · exact n4588_0_0j8
  · exact n4588_0_0j9
  · exact n4588_0_0j10
private theorem n4589_0_0j0 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t0
private theorem n4589_0_0j1 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t1
private theorem n4589_0_0j2 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t2
private theorem n4589_0_0j3 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t3
private theorem n4589_0_0j5 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t5
private theorem n4589_0_0j6 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4589_0_0v (fun _ => activeSpan127) n4589_0_0t6
private theorem n4589_0_0j7 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t7
private theorem n4589_0_0j8 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t8
private theorem n4589_0_0j9 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4589_0_0v (by simp) n4589_0_0t9
private theorem n4589_0_0j4 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4589_valid endpointValue4590_valid endpointPass4589_4
private theorem n4589_0_0j10 : SpanFeatureComponent (atomOwner ⟨4589,by decide⟩) 127 (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) (⟨16714751,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4589_valid endpointValue4590_valid endpointPass4589_10
theorem atomReplay4589 : Numerics.SpanFeatureBounds (atomOwner ⟨4589,by decide⟩) (atomSpan ⟨4589,by decide⟩) (atomLeft ⟨4589,by decide⟩) (atomRight ⟨4589,by decide⟩) := by
  have hs : atomSpan ⟨4589,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4589,by decide⟩ = (⟨28882647757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4589,by decide⟩ = (⟨16714751,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4589_0_0j0
  · exact n4589_0_0j1
  · exact n4589_0_0j2
  · exact n4589_0_0j3
  · exact n4589_0_0j4
  · exact n4589_0_0j5
  · exact n4589_0_0j6
  · exact n4589_0_0j7
  · exact n4589_0_0j8
  · exact n4589_0_0j9
  · exact n4589_0_0j10
private theorem n4590_0_0j0 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t0
private theorem n4590_0_0j1 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t1
private theorem n4590_0_0j2 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t2
private theorem n4590_0_0j3 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t3
private theorem n4590_0_0j5 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t5
private theorem n4590_0_0j6 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4590_0_0v (fun _ => activeSpan127) n4590_0_0t6
private theorem n4590_0_0j7 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t7
private theorem n4590_0_0j8 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t8
private theorem n4590_0_0j9 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4590_0_0v (by simp) n4590_0_0t9
private theorem n4590_0_0j4 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4590_valid endpointValue4591_valid endpointPass4590_4
private theorem n4590_0_0j10 : SpanFeatureComponent (atomOwner ⟨4590,by decide⟩) 127 (⟨16714751,26214400,by decide,by decide⟩ : ℚ) (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4590_valid endpointValue4591_valid endpointPass4590_10
theorem atomReplay4590 : Numerics.SpanFeatureBounds (atomOwner ⟨4590,by decide⟩) (atomSpan ⟨4590,by decide⟩) (atomLeft ⟨4590,by decide⟩) (atomRight ⟨4590,by decide⟩) := by
  have hs : atomSpan ⟨4590,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4590,by decide⟩ = (⟨16714751,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4590,by decide⟩ = (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4590_0_0j0
  · exact n4590_0_0j1
  · exact n4590_0_0j2
  · exact n4590_0_0j3
  · exact n4590_0_0j4
  · exact n4590_0_0j5
  · exact n4590_0_0j6
  · exact n4590_0_0j7
  · exact n4590_0_0j8
  · exact n4590_0_0j9
  · exact n4590_0_0j10
private theorem n4591_0_0j0 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t0
private theorem n4591_0_0j1 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t1
private theorem n4591_0_0j2 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t2
private theorem n4591_0_0j3 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t3
private theorem n4591_0_0j5 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t5
private theorem n4591_0_0j6 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4591_0_0v (fun _ => activeSpan127) n4591_0_0t6
private theorem n4591_0_0j7 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t7
private theorem n4591_0_0j8 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t8
private theorem n4591_0_0j9 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4591_0_0v (by simp) n4591_0_0t9
private theorem n4591_0_0j4 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4591_valid endpointValue4592_valid endpointPass4591_4
private theorem n4591_0_0j10 : SpanFeatureComponent (atomOwner ⟨4591,by decide⟩) 127 (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4591_valid endpointValue4592_valid endpointPass4591_10
theorem atomReplay4591 : Numerics.SpanFeatureBounds (atomOwner ⟨4591,by decide⟩) (atomSpan ⟨4591,by decide⟩) (atomLeft ⟨4591,by decide⟩) (atomRight ⟨4591,by decide⟩) := by
  have hs : atomSpan ⟨4591,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4591,by decide⟩ = (⟨28883531627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4591,by decide⟩ = (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4591_0_0j0
  · exact n4591_0_0j1
  · exact n4591_0_0j2
  · exact n4591_0_0j3
  · exact n4591_0_0j4
  · exact n4591_0_0j5
  · exact n4591_0_0j6
  · exact n4591_0_0j7
  · exact n4591_0_0j8
  · exact n4591_0_0j9
  · exact n4591_0_0j10
private theorem n4592_0_0j0 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t0
private theorem n4592_0_0j1 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t1
private theorem n4592_0_0j2 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t2
private theorem n4592_0_0j3 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t3
private theorem n4592_0_0j5 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t5
private theorem n4592_0_0j6 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4592_0_0v (fun _ => activeSpan127) n4592_0_0t6
private theorem n4592_0_0j7 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t7
private theorem n4592_0_0j8 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t8
private theorem n4592_0_0j9 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4592_0_0v (by simp) n4592_0_0t9
private theorem n4592_0_0j4 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4592_valid endpointValue4593_valid endpointPass4592_4
private theorem n4592_0_0j10 : SpanFeatureComponent (atomOwner ⟨4592,by decide⟩) 127 (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) (⟨213958631,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4592_valid endpointValue4593_valid endpointPass4592_10
theorem atomReplay4592 : Numerics.SpanFeatureBounds (atomOwner ⟨4592,by decide⟩) (atomSpan ⟨4592,by decide⟩) (atomLeft ⟨4592,by decide⟩) (atomRight ⟨4592,by decide⟩) := by
  have hs : atomSpan ⟨4592,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4592,by decide⟩ = (⟨3610496681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4592,by decide⟩ = (⟨213958631,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4592_0_0j0
  · exact n4592_0_0j1
  · exact n4592_0_0j2
  · exact n4592_0_0j3
  · exact n4592_0_0j4
  · exact n4592_0_0j5
  · exact n4592_0_0j6
  · exact n4592_0_0j7
  · exact n4592_0_0j8
  · exact n4592_0_0j9
  · exact n4592_0_0j10
private theorem n4593_0_0j0 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t0
private theorem n4593_0_0j1 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t1
private theorem n4593_0_0j2 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t2
private theorem n4593_0_0j3 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t3
private theorem n4593_0_0j5 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t5
private theorem n4593_0_0j6 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4593_0_0v (fun _ => activeSpan127) n4593_0_0t6
private theorem n4593_0_0j7 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t7
private theorem n4593_0_0j8 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t8
private theorem n4593_0_0j9 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4593_0_0v (by simp) n4593_0_0t9
private theorem n4593_0_0j4 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4593_valid endpointValue4594_valid endpointPass4593_4
private theorem n4593_0_0j10 : SpanFeatureComponent (atomOwner ⟨4593,by decide⟩) 127 (⟨213958631,335544320,by decide,by decide⟩ : ℚ) (⟨7051967,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4593_valid endpointValue4594_valid endpointPass4593_10
theorem atomReplay4593 : Numerics.SpanFeatureBounds (atomOwner ⟨4593,by decide⟩) (atomSpan ⟨4593,by decide⟩) (atomLeft ⟨4593,by decide⟩) (atomRight ⟨4593,by decide⟩) := by
  have hs : atomSpan ⟨4593,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4593,by decide⟩ = (⟨213958631,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4593,by decide⟩ = (⟨7051967,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4593_0_0j0
  · exact n4593_0_0j1
  · exact n4593_0_0j2
  · exact n4593_0_0j3
  · exact n4593_0_0j4
  · exact n4593_0_0j5
  · exact n4593_0_0j6
  · exact n4593_0_0j7
  · exact n4593_0_0j8
  · exact n4593_0_0j9
  · exact n4593_0_0j10
private theorem n4594_0_0j0 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t0
private theorem n4594_0_0j1 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t1
private theorem n4594_0_0j2 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t2
private theorem n4594_0_0j3 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t3
private theorem n4594_0_0j5 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t5
private theorem n4594_0_0j6 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4594_0_0v (fun _ => activeSpan127) n4594_0_0t6
private theorem n4594_0_0j7 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t7
private theorem n4594_0_0j8 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t8
private theorem n4594_0_0j9 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4594_0_0v (by simp) n4594_0_0t9
private theorem n4594_0_0j4 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4594_valid endpointValue4595_valid endpointPass4594_4
private theorem n4594_0_0j10 : SpanFeatureComponent (atomOwner ⟨4594,by decide⟩) 127 (⟨7051967,11059200,by decide,by decide⟩ : ℚ) (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4594_valid endpointValue4595_valid endpointPass4594_10
theorem atomReplay4594 : Numerics.SpanFeatureBounds (atomOwner ⟨4594,by decide⟩) (atomSpan ⟨4594,by decide⟩) (atomLeft ⟨4594,by decide⟩) (atomRight ⟨4594,by decide⟩) := by
  have hs : atomSpan ⟨4594,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4594,by decide⟩ = (⟨7051967,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4594,by decide⟩ = (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4594_0_0j0
  · exact n4594_0_0j1
  · exact n4594_0_0j2
  · exact n4594_0_0j3
  · exact n4594_0_0j4
  · exact n4594_0_0j5
  · exact n4594_0_0j6
  · exact n4594_0_0j7
  · exact n4594_0_0j8
  · exact n4594_0_0j9
  · exact n4594_0_0j10
private theorem n4595_0_0j0 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t0
private theorem n4595_0_0j1 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t1
private theorem n4595_0_0j2 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t2
private theorem n4595_0_0j3 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t3
private theorem n4595_0_0j5 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t5
private theorem n4595_0_0j6 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4595_0_0v (fun _ => activeSpan127) n4595_0_0t6
private theorem n4595_0_0j7 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t7
private theorem n4595_0_0j8 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t8
private theorem n4595_0_0j9 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4595_0_0v (by simp) n4595_0_0t9
private theorem n4595_0_0j4 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4595_valid endpointValue4596_valid endpointPass4595_4
private theorem n4595_0_0j10 : SpanFeatureComponent (atomOwner ⟨4595,by decide⟩) 127 (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) (⟨133730277,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4595_valid endpointValue4596_valid endpointPass4595_10
theorem atomReplay4595 : Numerics.SpanFeatureBounds (atomOwner ⟨4595,by decide⟩) (atomSpan ⟨4595,by decide⟩) (atomLeft ⟨4595,by decide⟩) (atomRight ⟨4595,by decide⟩) := by
  have hs : atomSpan ⟨4595,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4595,by decide⟩ = (⟨28885298383,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4595,by decide⟩ = (⟨133730277,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4595_0_0j0
  · exact n4595_0_0j1
  · exact n4595_0_0j2
  · exact n4595_0_0j3
  · exact n4595_0_0j4
  · exact n4595_0_0j5
  · exact n4595_0_0j6
  · exact n4595_0_0j7
  · exact n4595_0_0j8
  · exact n4595_0_0j9
  · exact n4595_0_0j10
private theorem n4596_0_0j0 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t0
private theorem n4596_0_0j1 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t1
private theorem n4596_0_0j2 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t2
private theorem n4596_0_0j3 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t3
private theorem n4596_0_0j5 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t5
private theorem n4596_0_0j6 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4596_0_0v (fun _ => activeSpan127) n4596_0_0t6
private theorem n4596_0_0j7 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t7
private theorem n4596_0_0j8 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t8
private theorem n4596_0_0j9 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4596_0_0v (by simp) n4596_0_0t9
private theorem n4596_0_0j4 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4596_valid endpointValue4597_valid endpointPass4596_4
private theorem n4596_0_0j10 : SpanFeatureComponent (atomOwner ⟨4596,by decide⟩) 127 (⟨133730277,209715200,by decide,by decide⟩ : ℚ) (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4596_valid endpointValue4597_valid endpointPass4596_10
theorem atomReplay4596 : Numerics.SpanFeatureBounds (atomOwner ⟨4596,by decide⟩) (atomSpan ⟨4596,by decide⟩) (atomLeft ⟨4596,by decide⟩) (atomRight ⟨4596,by decide⟩) := by
  have hs : atomSpan ⟨4596,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4596,by decide⟩ = (⟨133730277,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4596,by decide⟩ = (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4596_0_0j0
  · exact n4596_0_0j1
  · exact n4596_0_0j2
  · exact n4596_0_0j3
  · exact n4596_0_0j4
  · exact n4596_0_0j5
  · exact n4596_0_0j6
  · exact n4596_0_0j7
  · exact n4596_0_0j8
  · exact n4596_0_0j9
  · exact n4596_0_0j10
private theorem n4597_0_0j0 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t0
private theorem n4597_0_0j1 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t1
private theorem n4597_0_0j2 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t2
private theorem n4597_0_0j3 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t3
private theorem n4597_0_0j5 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t5
private theorem n4597_0_0j6 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4597_0_0v (fun _ => activeSpan127) n4597_0_0t6
private theorem n4597_0_0j7 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t7
private theorem n4597_0_0j8 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t8
private theorem n4597_0_0j9 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4597_0_0v (by simp) n4597_0_0t9
private theorem n4597_0_0j4 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4597_valid endpointValue4598_valid endpointPass4597_4
private theorem n4597_0_0j10 : SpanFeatureComponent (atomOwner ⟨4597,by decide⟩) 127 (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) (⟨18054139,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4597_valid endpointValue4598_valid endpointPass4597_10
theorem atomReplay4597 : Numerics.SpanFeatureBounds (atomOwner ⟨4597,by decide⟩) (atomSpan ⟨4597,by decide⟩) (atomLeft ⟨4597,by decide⟩) (atomRight ⟨4597,by decide⟩) := by
  have hs : atomSpan ⟨4597,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4597,by decide⟩ = (⟨28886181173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4597,by decide⟩ = (⟨18054139,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4597_0_0j0
  · exact n4597_0_0j1
  · exact n4597_0_0j2
  · exact n4597_0_0j3
  · exact n4597_0_0j4
  · exact n4597_0_0j5
  · exact n4597_0_0j6
  · exact n4597_0_0j7
  · exact n4597_0_0j8
  · exact n4597_0_0j9
  · exact n4597_0_0j10
private theorem n4598_0_0j0 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t0
private theorem n4598_0_0j1 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t1
private theorem n4598_0_0j2 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t2
private theorem n4598_0_0j3 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t3
private theorem n4598_0_0j5 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t5
private theorem n4598_0_0j6 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4598_0_0v (fun _ => activeSpan127) n4598_0_0t6
private theorem n4598_0_0j7 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t7
private theorem n4598_0_0j8 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t8
private theorem n4598_0_0j9 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4598_0_0v (by simp) n4598_0_0t9
private theorem n4598_0_0j4 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4598_valid endpointValue4599_valid endpointPass4598_4
private theorem n4598_0_0j10 : SpanFeatureComponent (atomOwner ⟨4598,by decide⟩) 127 (⟨18054139,28311552,by decide,by decide⟩ : ℚ) (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4598_valid endpointValue4599_valid endpointPass4598_10
theorem atomReplay4598 : Numerics.SpanFeatureBounds (atomOwner ⟨4598,by decide⟩) (atomSpan ⟨4598,by decide⟩) (atomLeft ⟨4598,by decide⟩) (atomRight ⟨4598,by decide⟩) := by
  have hs : atomSpan ⟨4598,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4598,by decide⟩ = (⟨18054139,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4598,by decide⟩ = (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4598_0_0j0
  · exact n4598_0_0j1
  · exact n4598_0_0j2
  · exact n4598_0_0j3
  · exact n4598_0_0j4
  · exact n4598_0_0j5
  · exact n4598_0_0j6
  · exact n4598_0_0j7
  · exact n4598_0_0j8
  · exact n4598_0_0j9
  · exact n4598_0_0j10
private theorem n4599_0_0j0 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t0
private theorem n4599_0_0j1 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t1
private theorem n4599_0_0j2 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t2
private theorem n4599_0_0j3 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t3
private theorem n4599_0_0j5 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t5
private theorem n4599_0_0j6 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4599_0_0v (fun _ => activeSpan127) n4599_0_0t6
private theorem n4599_0_0j7 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t7
private theorem n4599_0_0j8 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t8
private theorem n4599_0_0j9 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4599_0_0v (by simp) n4599_0_0t9
private theorem n4599_0_0j4 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4599_valid endpointValue4600_valid endpointPass4599_4
private theorem n4599_0_0j10 : SpanFeatureComponent (atomOwner ⟨4599,by decide⟩) 127 (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4599_valid endpointValue4600_valid endpointPass4599_10
theorem atomReplay4599 : Numerics.SpanFeatureBounds (atomOwner ⟨4599,by decide⟩) (atomSpan ⟨4599,by decide⟩) (atomLeft ⟨4599,by decide⟩) (atomRight ⟨4599,by decide⟩) := by
  have hs : atomSpan ⟨4599,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4599,by decide⟩ = (⟨1069891241,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4599,by decide⟩ = (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4599_0_0j0
  · exact n4599_0_0j1
  · exact n4599_0_0j2
  · exact n4599_0_0j3
  · exact n4599_0_0j4
  · exact n4599_0_0j5
  · exact n4599_0_0j6
  · exact n4599_0_0j7
  · exact n4599_0_0j8
  · exact n4599_0_0j9
  · exact n4599_0_0j10
private theorem n4600_0_0j0 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t0
private theorem n4600_0_0j1 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t1
private theorem n4600_0_0j2 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t2
private theorem n4600_0_0j3 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t3
private theorem n4600_0_0j5 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t5
private theorem n4600_0_0j6 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4600_0_0v (fun _ => activeSpan127) n4600_0_0t6
private theorem n4600_0_0j7 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t7
private theorem n4600_0_0j8 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t8
private theorem n4600_0_0j9 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4600_0_0v (by simp) n4600_0_0t9
private theorem n4600_0_0j4 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4600_valid endpointValue4601_valid endpointPass4600_4
private theorem n4600_0_0j10 : SpanFeatureComponent (atomOwner ⟨4600,by decide⟩) 127 (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4600_valid endpointValue4601_valid endpointPass4600_10
theorem atomReplay4600 : Numerics.SpanFeatureBounds (atomOwner ⟨4600,by decide⟩) (atomSpan ⟨4600,by decide⟩) (atomLeft ⟨4600,by decide⟩) (atomRight ⟨4600,by decide⟩) := by
  have hs : atomSpan ⟨4600,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4600,by decide⟩ = (⟨3610938061,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4600,by decide⟩ = (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4600_0_0j0
  · exact n4600_0_0j1
  · exact n4600_0_0j2
  · exact n4600_0_0j3
  · exact n4600_0_0j4
  · exact n4600_0_0j5
  · exact n4600_0_0j6
  · exact n4600_0_0j7
  · exact n4600_0_0j8
  · exact n4600_0_0j9
  · exact n4600_0_0j10
private theorem n4601_0_0j0 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t0
private theorem n4601_0_0j1 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t1
private theorem n4601_0_0j2 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t2
private theorem n4601_0_0j3 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t3
private theorem n4601_0_0j5 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t5
private theorem n4601_0_0j6 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4601_0_0v (fun _ => activeSpan127) n4601_0_0t6
private theorem n4601_0_0j7 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t7
private theorem n4601_0_0j8 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t8
private theorem n4601_0_0j9 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4601_0_0v (by simp) n4601_0_0t9
private theorem n4601_0_0j4 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4601_valid endpointValue4602_valid endpointPass4601_4
private theorem n4601_0_0j10 : SpanFeatureComponent (atomOwner ⟨4601,by decide⟩) 127 (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) (⟨2089727,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4601_valid endpointValue4602_valid endpointPass4601_10
theorem atomReplay4601 : Numerics.SpanFeatureBounds (atomOwner ⟨4601,by decide⟩) (atomSpan ⟨4601,by decide⟩) (atomLeft ⟨4601,by decide⟩) (atomRight ⟨4601,by decide⟩) := by
  have hs : atomSpan ⟨4601,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4601,by decide⟩ = (⟨28887945337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4601,by decide⟩ = (⟨2089727,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4601_0_0j0
  · exact n4601_0_0j1
  · exact n4601_0_0j2
  · exact n4601_0_0j3
  · exact n4601_0_0j4
  · exact n4601_0_0j5
  · exact n4601_0_0j6
  · exact n4601_0_0j7
  · exact n4601_0_0j8
  · exact n4601_0_0j9
  · exact n4601_0_0j10
private theorem n4602_0_0j0 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t0
private theorem n4602_0_0j1 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t1
private theorem n4602_0_0j2 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t2
private theorem n4602_0_0j3 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t3
private theorem n4602_0_0j5 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t5
private theorem n4602_0_0j6 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4602_0_0v (fun _ => activeSpan127) n4602_0_0t6
private theorem n4602_0_0j7 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t7
private theorem n4602_0_0j8 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t8
private theorem n4602_0_0j9 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4602_0_0v (by simp) n4602_0_0t9
private theorem n4602_0_0j4 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4602_valid endpointValue4603_valid endpointPass4602_4
private theorem n4602_0_0j10 : SpanFeatureComponent (atomOwner ⟨4602,by decide⟩) 127 (⟨2089727,3276800,by decide,by decide⟩ : ℚ) (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4602_valid endpointValue4603_valid endpointPass4602_10
theorem atomReplay4602 : Numerics.SpanFeatureBounds (atomOwner ⟨4602,by decide⟩) (atomSpan ⟨4602,by decide⟩) (atomLeft ⟨4602,by decide⟩) (atomRight ⟨4602,by decide⟩) := by
  have hs : atomSpan ⟨4602,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4602,by decide⟩ = (⟨2089727,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4602,by decide⟩ = (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4602_0_0j0
  · exact n4602_0_0j1
  · exact n4602_0_0j2
  · exact n4602_0_0j3
  · exact n4602_0_0j4
  · exact n4602_0_0j5
  · exact n4602_0_0j6
  · exact n4602_0_0j7
  · exact n4602_0_0j8
  · exact n4602_0_0j9
  · exact n4602_0_0j10
private theorem n4603_0_0j0 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t0
private theorem n4603_0_0j1 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t1
private theorem n4603_0_0j2 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t2
private theorem n4603_0_0j3 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t3
private theorem n4603_0_0j5 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t5
private theorem n4603_0_0j6 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4603_0_0v (fun _ => activeSpan127) n4603_0_0t6
private theorem n4603_0_0j7 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t7
private theorem n4603_0_0j8 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t8
private theorem n4603_0_0j9 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4603_0_0v (by simp) n4603_0_0t9
private theorem n4603_0_0j4 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4603_valid endpointValue4604_valid endpointPass4603_4
private theorem n4603_0_0j10 : SpanFeatureComponent (atomOwner ⟨4603,by decide⟩) 127 (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4603_valid endpointValue4604_valid endpointPass4603_10
theorem atomReplay4603 : Numerics.SpanFeatureBounds (atomOwner ⟨4603,by decide⟩) (atomSpan ⟨4603,by decide⟩) (atomLeft ⟨4603,by decide⟩) (atomRight ⟨4603,by decide⟩) := by
  have hs : atomSpan ⟨4603,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4603,by decide⟩ = (⟨5777765323,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4603,by decide⟩ = (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4603_0_0j0
  · exact n4603_0_0j1
  · exact n4603_0_0j2
  · exact n4603_0_0j3
  · exact n4603_0_0j4
  · exact n4603_0_0j5
  · exact n4603_0_0j6
  · exact n4603_0_0j7
  · exact n4603_0_0j8
  · exact n4603_0_0j9
  · exact n4603_0_0j10
private theorem n4604_0_0j0 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t0
private theorem n4604_0_0j1 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t1
private theorem n4604_0_0j2 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t2
private theorem n4604_0_0j3 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t3
private theorem n4604_0_0j5 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t5
private theorem n4604_0_0j6 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4604_0_0v (fun _ => activeSpan127) n4604_0_0t6
private theorem n4604_0_0j7 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t7
private theorem n4604_0_0j8 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t8
private theorem n4604_0_0j9 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4604_0_0v (by simp) n4604_0_0t9
private theorem n4604_0_0j4 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4604_valid endpointValue4605_valid endpointPass4604_4
private theorem n4604_0_0j10 : SpanFeatureComponent (atomOwner ⟨4604,by decide⟩) 127 (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4604_valid endpointValue4605_valid endpointPass4604_10
theorem atomReplay4604 : Numerics.SpanFeatureBounds (atomOwner ⟨4604,by decide⟩) (atomSpan ⟨4604,by decide⟩) (atomLeft ⟨4604,by decide⟩) (atomRight ⟨4604,by decide⟩) := by
  have hs : atomSpan ⟨4604,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4604,by decide⟩ = (⟨3611158379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4604,by decide⟩ = (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4604_0_0j0
  · exact n4604_0_0j1
  · exact n4604_0_0j2
  · exact n4604_0_0j3
  · exact n4604_0_0j4
  · exact n4604_0_0j5
  · exact n4604_0_0j6
  · exact n4604_0_0j7
  · exact n4604_0_0j8
  · exact n4604_0_0j9
  · exact n4604_0_0j10
private theorem n4605_0_0j0 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t0
private theorem n4605_0_0j1 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t1
private theorem n4605_0_0j2 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t2
private theorem n4605_0_0j3 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t3
private theorem n4605_0_0j5 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t5
private theorem n4605_0_0j6 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4605_0_0v (fun _ => activeSpan127) n4605_0_0t6
private theorem n4605_0_0j7 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t7
private theorem n4605_0_0j8 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t8
private theorem n4605_0_0j9 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4605_0_0v (by simp) n4605_0_0t9
private theorem n4605_0_0j4 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4605_valid endpointValue4606_valid endpointPass4605_4
private theorem n4605_0_0j10 : SpanFeatureComponent (atomOwner ⟨4605,by decide⟩) 127 (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) (⟨451408553,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4605_valid endpointValue4606_valid endpointPass4605_10
theorem atomReplay4605 : Numerics.SpanFeatureBounds (atomOwner ⟨4605,by decide⟩) (atomSpan ⟨4605,by decide⟩) (atomLeft ⟨4605,by decide⟩) (atomRight ⟨4605,by decide⟩) := by
  have hs : atomSpan ⟨4605,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4605,by decide⟩ = (⟨1069989159,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4605,by decide⟩ = (⟨451408553,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4605_0_0j0
  · exact n4605_0_0j1
  · exact n4605_0_0j2
  · exact n4605_0_0j3
  · exact n4605_0_0j4
  · exact n4605_0_0j5
  · exact n4605_0_0j6
  · exact n4605_0_0j7
  · exact n4605_0_0j8
  · exact n4605_0_0j9
  · exact n4605_0_0j10
private theorem n4606_0_0j0 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t0
private theorem n4606_0_0j1 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t1
private theorem n4606_0_0j2 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t2
private theorem n4606_0_0j3 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t3
private theorem n4606_0_0j5 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t5
private theorem n4606_0_0j6 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4606_0_0v (fun _ => activeSpan127) n4606_0_0t6
private theorem n4606_0_0j7 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t7
private theorem n4606_0_0j8 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t8
private theorem n4606_0_0j9 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4606_0_0v (by simp) n4606_0_0t9
private theorem n4606_0_0j4 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4606_valid endpointValue4607_valid endpointPass4606_4
private theorem n4606_0_0j10 : SpanFeatureComponent (atomOwner ⟨4606,by decide⟩) 127 (⟨451408553,707788800,by decide,by decide⟩ : ℚ) (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4606_valid endpointValue4607_valid endpointPass4606_10
theorem atomReplay4606 : Numerics.SpanFeatureBounds (atomOwner ⟨4606,by decide⟩) (atomSpan ⟨4606,by decide⟩) (atomLeft ⟨4606,by decide⟩) (atomRight ⟨4606,by decide⟩) := by
  have hs : atomSpan ⟨4606,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4606,by decide⟩ = (⟨451408553,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4606,by decide⟩ = (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4606_0_0j0
  · exact n4606_0_0j1
  · exact n4606_0_0j2
  · exact n4606_0_0j3
  · exact n4606_0_0j4
  · exact n4606_0_0j5
  · exact n4606_0_0j6
  · exact n4606_0_0j7
  · exact n4606_0_0j8
  · exact n4606_0_0j9
  · exact n4606_0_0j10
private theorem n4607_0_0j0 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t0
private theorem n4607_0_0j1 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t1
private theorem n4607_0_0j2 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t2
private theorem n4607_0_0j3 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t3
private theorem n4607_0_0j5 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t5
private theorem n4607_0_0j6 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4607_0_0v (fun _ => activeSpan127) n4607_0_0t6
private theorem n4607_0_0j7 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t7
private theorem n4607_0_0j8 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t8
private theorem n4607_0_0j9 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4607_0_0v (by simp) n4607_0_0t9
private theorem n4607_0_0j4 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4607_valid endpointValue4608_valid endpointPass4607_4
private theorem n4607_0_0j10 : SpanFeatureComponent (atomOwner ⟨4607,by decide⟩) 127 (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) (⟨26750951,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4607_valid endpointValue4608_valid endpointPass4607_10
theorem atomReplay4607 : Numerics.SpanFeatureBounds (atomOwner ⟨4607,by decide⟩) (atomSpan ⟨4607,by decide⟩) (atomLeft ⟨4607,by decide⟩) (atomRight ⟨4607,by decide⟩) := by
  have hs : atomSpan ⟨4607,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4607,by decide⟩ = (⟨28890587323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4607,by decide⟩ = (⟨26750951,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4607_0_0j0
  · exact n4607_0_0j1
  · exact n4607_0_0j2
  · exact n4607_0_0j3
  · exact n4607_0_0j4
  · exact n4607_0_0j5
  · exact n4607_0_0j6
  · exact n4607_0_0j7
  · exact n4607_0_0j8
  · exact n4607_0_0j9
  · exact n4607_0_0j10

theorem replayPart143 : CoversIndices AtomReplayed 4576 4608 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4576 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4576
  · intro h
    exact atomReplay4577
  · intro h
    exact atomReplay4578
  · intro h
    exact atomReplay4579
  · intro h
    exact atomReplay4580
  · intro h
    exact atomReplay4581
  · intro h
    exact atomReplay4582
  · intro h
    exact atomReplay4583
  · intro h
    exact atomReplay4584
  · intro h
    exact atomReplay4585
  · intro h
    exact atomReplay4586
  · intro h
    exact atomReplay4587
  · intro h
    exact atomReplay4588
  · intro h
    exact atomReplay4589
  · intro h
    exact atomReplay4590
  · intro h
    exact atomReplay4591
  · intro h
    exact atomReplay4592
  · intro h
    exact atomReplay4593
  · intro h
    exact atomReplay4594
  · intro h
    exact atomReplay4595
  · intro h
    exact atomReplay4596
  · intro h
    exact atomReplay4597
  · intro h
    exact atomReplay4598
  · intro h
    exact atomReplay4599
  · intro h
    exact atomReplay4600
  · intro h
    exact atomReplay4601
  · intro h
    exact atomReplay4602
  · intro h
    exact atomReplay4603
  · intro h
    exact atomReplay4604
  · intro h
    exact atomReplay4605
  · intro h
    exact atomReplay4606
  · intro h
    exact atomReplay4607
end Frankl.CertificateFeature
