import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part133
import Frankl.CertificateFeatureReplay.Part131
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4256_0_0j0 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t0
private theorem n4256_0_0j1 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t1
private theorem n4256_0_0j2 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t2
private theorem n4256_0_0j3 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t3
private theorem n4256_0_0j5 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t5
private theorem n4256_0_0j6 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4256_0_0v (fun _ => activeSpan127) n4256_0_0t6
private theorem n4256_0_0j7 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t7
private theorem n4256_0_0j8 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t8
private theorem n4256_0_0j9 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4256_0_0v (by simp) n4256_0_0t9
private theorem n4256_0_0j4 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4256_valid endpointValue4257_valid endpointPass4256_4
private theorem n4256_0_0j10 : SpanFeatureComponent (atomOwner ⟨4256,by decide⟩) 127 (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) (⟨16648419,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4256_valid endpointValue4257_valid endpointPass4256_10
theorem atomReplay4256 : Numerics.SpanFeatureBounds (atomOwner ⟨4256,by decide⟩) (atomSpan ⟨4256,by decide⟩) (atomLeft ⟨4256,by decide⟩) (atomRight ⟨4256,by decide⟩) := by
  have hs : atomSpan ⟨4256,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4256,by decide⟩ = (⟨3596027131,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4256,by decide⟩ = (⟨16648419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4256_0_0j0
  · exact n4256_0_0j1
  · exact n4256_0_0j2
  · exact n4256_0_0j3
  · exact n4256_0_0j4
  · exact n4256_0_0j5
  · exact n4256_0_0j6
  · exact n4256_0_0j7
  · exact n4256_0_0j8
  · exact n4256_0_0j9
  · exact n4256_0_0j10
private theorem n4257_0_0j0 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t0
private theorem n4257_0_0j1 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t1
private theorem n4257_0_0j2 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t2
private theorem n4257_0_0j3 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t3
private theorem n4257_0_0j5 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t5
private theorem n4257_0_0j6 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4257_0_0v (fun _ => activeSpan127) n4257_0_0t6
private theorem n4257_0_0j7 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t7
private theorem n4257_0_0j8 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t8
private theorem n4257_0_0j9 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4257_0_0v (by simp) n4257_0_0t9
private theorem n4257_0_0j4 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4257_valid endpointValue4258_valid endpointPass4257_4
private theorem n4257_0_0j10 : SpanFeatureComponent (atomOwner ⟨4257,by decide⟩) 127 (⟨16648419,26214400,by decide,by decide⟩ : ℚ) (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4257_valid endpointValue4258_valid endpointPass4257_10
theorem atomReplay4257 : Numerics.SpanFeatureBounds (atomOwner ⟨4257,by decide⟩) (atomSpan ⟨4257,by decide⟩) (atomLeft ⟨4257,by decide⟩) (atomRight ⟨4257,by decide⟩) := by
  have hs : atomSpan ⟨4257,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4257,by decide⟩ = (⟨16648419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4257,by decide⟩ = (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4257_0_0j0
  · exact n4257_0_0j1
  · exact n4257_0_0j2
  · exact n4257_0_0j3
  · exact n4257_0_0j4
  · exact n4257_0_0j5
  · exact n4257_0_0j6
  · exact n4257_0_0j7
  · exact n4257_0_0j8
  · exact n4257_0_0j9
  · exact n4257_0_0j10
private theorem n4258_0_0j0 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t0
private theorem n4258_0_0j1 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t1
private theorem n4258_0_0j2 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t2
private theorem n4258_0_0j3 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t3
private theorem n4258_0_0j5 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t5
private theorem n4258_0_0j6 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4258_0_0v (fun _ => activeSpan127) n4258_0_0t6
private theorem n4258_0_0j7 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t7
private theorem n4258_0_0j8 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t8
private theorem n4258_0_0j9 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4258_0_0v (by simp) n4258_0_0t9
private theorem n4258_0_0j4 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4258_valid endpointValue4259_valid endpointPass4258_4
private theorem n4258_0_0j10 : SpanFeatureComponent (atomOwner ⟨4258,by decide⟩) 127 (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) (⟨21949,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4258_valid endpointValue4259_valid endpointPass4258_10
theorem atomReplay4258 : Numerics.SpanFeatureBounds (atomOwner ⟨4258,by decide⟩) (atomSpan ⟨4258,by decide⟩) (atomLeft ⟨4258,by decide⟩) (atomRight ⟨4258,by decide⟩) := by
  have hs : atomSpan ⟨4258,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4258,by decide⟩ = (⟨3596090849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4258,by decide⟩ = (⟨21949,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4258_0_0j0
  · exact n4258_0_0j1
  · exact n4258_0_0j2
  · exact n4258_0_0j3
  · exact n4258_0_0j4
  · exact n4258_0_0j5
  · exact n4258_0_0j6
  · exact n4258_0_0j7
  · exact n4258_0_0j8
  · exact n4258_0_0j9
  · exact n4258_0_0j10
private theorem n4259_0_0j0 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t0
private theorem n4259_0_0j1 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t1
private theorem n4259_0_0j2 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t2
private theorem n4259_0_0j3 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t3
private theorem n4259_0_0j5 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t5
private theorem n4259_0_0j6 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4259_0_0v (fun _ => activeSpan127) n4259_0_0t6
private theorem n4259_0_0j7 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t7
private theorem n4259_0_0j8 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t8
private theorem n4259_0_0j9 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4259_0_0v (by simp) n4259_0_0t9
private theorem n4259_0_0j4 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4259_valid endpointValue4260_valid endpointPass4259_4
private theorem n4259_0_0j10 : SpanFeatureComponent (atomOwner ⟨4259,by decide⟩) 127 (⟨21949,34560,by decide,by decide⟩ : ℚ) (⟨133191053,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4259_valid endpointValue4260_valid endpointPass4259_10
theorem atomReplay4259 : Numerics.SpanFeatureBounds (atomOwner ⟨4259,by decide⟩) (atomSpan ⟨4259,by decide⟩) (atomLeft ⟨4259,by decide⟩) (atomRight ⟨4259,by decide⟩) := by
  have hs : atomSpan ⟨4259,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4259,by decide⟩ = (⟨21949,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4259,by decide⟩ = (⟨133191053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4259_0_0j0
  · exact n4259_0_0j1
  · exact n4259_0_0j2
  · exact n4259_0_0j3
  · exact n4259_0_0j4
  · exact n4259_0_0j5
  · exact n4259_0_0j6
  · exact n4259_0_0j7
  · exact n4259_0_0j8
  · exact n4259_0_0j9
  · exact n4259_0_0j10
private theorem n4260_0_0j0 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t0
private theorem n4260_0_0j1 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t1
private theorem n4260_0_0j2 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t2
private theorem n4260_0_0j3 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t3
private theorem n4260_0_0j5 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t5
private theorem n4260_0_0j6 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4260_0_0v (fun _ => activeSpan127) n4260_0_0t6
private theorem n4260_0_0j7 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t7
private theorem n4260_0_0j8 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t8
private theorem n4260_0_0j9 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4260_0_0v (by simp) n4260_0_0t9
private theorem n4260_0_0j4 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4260_valid endpointValue4261_valid endpointPass4260_4
private theorem n4260_0_0j10 : SpanFeatureComponent (atomOwner ⟨4260,by decide⟩) 127 (⟨133191053,209715200,by decide,by decide⟩ : ℚ) (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4260_valid endpointValue4261_valid endpointPass4260_10
theorem atomReplay4260 : Numerics.SpanFeatureBounds (atomOwner ⟨4260,by decide⟩) (atomSpan ⟨4260,by decide⟩) (atomLeft ⟨4260,by decide⟩) (atomRight ⟨4260,by decide⟩) := by
  have hs : atomSpan ⟨4260,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4260,by decide⟩ = (⟨133191053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4260,by decide⟩ = (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4260_0_0j0
  · exact n4260_0_0j1
  · exact n4260_0_0j2
  · exact n4260_0_0j3
  · exact n4260_0_0j4
  · exact n4260_0_0j5
  · exact n4260_0_0j6
  · exact n4260_0_0j7
  · exact n4260_0_0j8
  · exact n4260_0_0j9
  · exact n4260_0_0j10
private theorem n4261_0_0j0 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t0
private theorem n4261_0_0j1 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t1
private theorem n4261_0_0j2 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t2
private theorem n4261_0_0j3 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t3
private theorem n4261_0_0j5 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t5
private theorem n4261_0_0j6 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4261_0_0v (fun _ => activeSpan127) n4261_0_0t6
private theorem n4261_0_0j7 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t7
private theorem n4261_0_0j8 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t8
private theorem n4261_0_0j9 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4261_0_0v (by simp) n4261_0_0t9
private theorem n4261_0_0j4 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4261_valid endpointValue4262_valid endpointPass4261_4
private theorem n4261_0_0j10 : SpanFeatureComponent (atomOwner ⟨4261,by decide⟩) 127 (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) (⟨449524207,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4261_valid endpointValue4262_valid endpointPass4261_10
theorem atomReplay4261 : Numerics.SpanFeatureBounds (atomOwner ⟨4261,by decide⟩) (atomSpan ⟨4261,by decide⟩) (atomLeft ⟨4261,by decide⟩) (atomRight ⟨4261,by decide⟩) := by
  have hs : atomSpan ⟨4261,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4261,by decide⟩ = (⟨28769407397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4261,by decide⟩ = (⟨449524207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4261_0_0j0
  · exact n4261_0_0j1
  · exact n4261_0_0j2
  · exact n4261_0_0j3
  · exact n4261_0_0j4
  · exact n4261_0_0j5
  · exact n4261_0_0j6
  · exact n4261_0_0j7
  · exact n4261_0_0j8
  · exact n4261_0_0j9
  · exact n4261_0_0j10
private theorem n4262_0_0j0 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t0
private theorem n4262_0_0j1 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t1
private theorem n4262_0_0j2 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t2
private theorem n4262_0_0j3 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t3
private theorem n4262_0_0j5 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t5
private theorem n4262_0_0j6 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4262_0_0v (fun _ => activeSpan127) n4262_0_0t6
private theorem n4262_0_0j7 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t7
private theorem n4262_0_0j8 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t8
private theorem n4262_0_0j9 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4262_0_0v (by simp) n4262_0_0t9
private theorem n4262_0_0j4 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4262_valid endpointValue4263_valid endpointPass4262_4
private theorem n4262_0_0j10 : SpanFeatureComponent (atomOwner ⟨4262,by decide⟩) 127 (⟨449524207,707788800,by decide,by decide⟩ : ℚ) (⟨213108837,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4262_valid endpointValue4263_valid endpointPass4262_10
theorem atomReplay4262 : Numerics.SpanFeatureBounds (atomOwner ⟨4262,by decide⟩) (atomSpan ⟨4262,by decide⟩) (atomLeft ⟨4262,by decide⟩) (atomRight ⟨4262,by decide⟩) := by
  have hs : atomSpan ⟨4262,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4262,by decide⟩ = (⟨449524207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4262,by decide⟩ = (⟨213108837,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4262_0_0j0
  · exact n4262_0_0j1
  · exact n4262_0_0j2
  · exact n4262_0_0j3
  · exact n4262_0_0j4
  · exact n4262_0_0j5
  · exact n4262_0_0j6
  · exact n4262_0_0j7
  · exact n4262_0_0j8
  · exact n4262_0_0j9
  · exact n4262_0_0j10
private theorem n4263_0_0j0 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t0
private theorem n4263_0_0j1 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t1
private theorem n4263_0_0j2 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t2
private theorem n4263_0_0j3 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t3
private theorem n4263_0_0j5 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t5
private theorem n4263_0_0j6 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4263_0_0v (fun _ => activeSpan127) n4263_0_0t6
private theorem n4263_0_0j7 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t7
private theorem n4263_0_0j8 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t8
private theorem n4263_0_0j9 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4263_0_0v (by simp) n4263_0_0t9
private theorem n4263_0_0j4 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4263_valid endpointValue4264_valid endpointPass4263_4
private theorem n4263_0_0j10 : SpanFeatureComponent (atomOwner ⟨4263,by decide⟩) 127 (⟨213108837,335544320,by decide,by decide⟩ : ℚ) (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4263_valid endpointValue4264_valid endpointPass4263_10
theorem atomReplay4263 : Numerics.SpanFeatureBounds (atomOwner ⟨4263,by decide⟩) (atomSpan ⟨4263,by decide⟩) (atomLeft ⟨4263,by decide⟩) (atomRight ⟨4263,by decide⟩) := by
  have hs : atomSpan ⟨4263,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4263,by decide⟩ = (⟨213108837,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4263,by decide⟩ = (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4263_0_0j0
  · exact n4263_0_0j1
  · exact n4263_0_0j2
  · exact n4263_0_0j3
  · exact n4263_0_0j4
  · exact n4263_0_0j5
  · exact n4263_0_0j6
  · exact n4263_0_0j7
  · exact n4263_0_0j8
  · exact n4263_0_0j9
  · exact n4263_0_0j10
private theorem n4264_0_0j0 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t0
private theorem n4264_0_0j1 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t1
private theorem n4264_0_0j2 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t2
private theorem n4264_0_0j3 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t3
private theorem n4264_0_0j5 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t5
private theorem n4264_0_0j6 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4264_0_0v (fun _ => activeSpan127) n4264_0_0t6
private theorem n4264_0_0j7 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t7
private theorem n4264_0_0j8 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t8
private theorem n4264_0_0j9 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4264_0_0v (by simp) n4264_0_0t9
private theorem n4264_0_0j4 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4264_valid endpointValue4265_valid endpointPass4264_4
private theorem n4264_0_0j10 : SpanFeatureComponent (atomOwner ⟨4264,by decide⟩) 127 (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4264_valid endpointValue4265_valid endpointPass4264_10
theorem atomReplay4264 : Numerics.SpanFeatureBounds (atomOwner ⟨4264,by decide⟩) (atomSpan ⟨4264,by decide⟩) (atomLeft ⟨4264,by decide⟩) (atomRight ⟨4264,by decide⟩) := by
  have hs : atomSpan ⟨4264,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4264,by decide⟩ = (⟨3596229829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4264,by decide⟩ = (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4264_0_0j0
  · exact n4264_0_0j1
  · exact n4264_0_0j2
  · exact n4264_0_0j3
  · exact n4264_0_0j4
  · exact n4264_0_0j5
  · exact n4264_0_0j6
  · exact n4264_0_0j7
  · exact n4264_0_0j8
  · exact n4264_0_0j9
  · exact n4264_0_0j10
private theorem n4265_0_0j0 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t0
private theorem n4265_0_0j1 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t1
private theorem n4265_0_0j2 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t2
private theorem n4265_0_0j3 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t3
private theorem n4265_0_0j5 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t5
private theorem n4265_0_0j6 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4265_0_0v (fun _ => activeSpan127) n4265_0_0t6
private theorem n4265_0_0j7 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t7
private theorem n4265_0_0j8 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t8
private theorem n4265_0_0j9 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4265_0_0v (by simp) n4265_0_0t9
private theorem n4265_0_0j4 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4265_valid endpointValue4266_valid endpointPass4265_4
private theorem n4265_0_0j10 : SpanFeatureComponent (atomOwner ⟨4265,by decide⟩) 127 (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) (⟨2081173,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4265_valid endpointValue4266_valid endpointPass4265_10
theorem atomReplay4265 : Numerics.SpanFeatureBounds (atomOwner ⟨4265,by decide⟩) (atomSpan ⟨4265,by decide⟩) (atomLeft ⟨4265,by decide⟩) (atomRight ⟨4265,by decide⟩) := by
  have hs : atomSpan ⟨4265,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4265,by decide⟩ = (⟨28769986153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4265,by decide⟩ = (⟨2081173,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4265_0_0j0
  · exact n4265_0_0j1
  · exact n4265_0_0j2
  · exact n4265_0_0j3
  · exact n4265_0_0j4
  · exact n4265_0_0j5
  · exact n4265_0_0j6
  · exact n4265_0_0j7
  · exact n4265_0_0j8
  · exact n4265_0_0j9
  · exact n4265_0_0j10
private theorem n4266_0_0j0 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t0
private theorem n4266_0_0j1 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t1
private theorem n4266_0_0j2 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t2
private theorem n4266_0_0j3 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t3
private theorem n4266_0_0j5 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t5
private theorem n4266_0_0j6 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4266_0_0v (fun _ => activeSpan127) n4266_0_0t6
private theorem n4266_0_0j7 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t7
private theorem n4266_0_0j8 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t8
private theorem n4266_0_0j9 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4266_0_0v (by simp) n4266_0_0t9
private theorem n4266_0_0j4 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4266_valid endpointValue4267_valid endpointPass4266_4
private theorem n4266_0_0j10 : SpanFeatureComponent (atomOwner ⟨4266,by decide⟩) 127 (⟨2081173,3276800,by decide,by decide⟩ : ℚ) (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4266_valid endpointValue4267_valid endpointPass4266_10
theorem atomReplay4266 : Numerics.SpanFeatureBounds (atomOwner ⟨4266,by decide⟩) (atomSpan ⟨4266,by decide⟩) (atomLeft ⟨4266,by decide⟩) (atomRight ⟨4266,by decide⟩) := by
  have hs : atomSpan ⟨4266,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4266,by decide⟩ = (⟨2081173,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4266,by decide⟩ = (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4266_0_0j0
  · exact n4266_0_0j1
  · exact n4266_0_0j2
  · exact n4266_0_0j3
  · exact n4266_0_0j4
  · exact n4266_0_0j5
  · exact n4266_0_0j6
  · exact n4266_0_0j7
  · exact n4266_0_0j8
  · exact n4266_0_0j9
  · exact n4266_0_0j10
private theorem n4267_0_0j0 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t0
private theorem n4267_0_0j1 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t1
private theorem n4267_0_0j2 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t2
private theorem n4267_0_0j3 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t3
private theorem n4267_0_0j5 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t5
private theorem n4267_0_0j6 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4267_0_0v (fun _ => activeSpan127) n4267_0_0t6
private theorem n4267_0_0j7 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t7
private theorem n4267_0_0j8 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t8
private theorem n4267_0_0j9 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4267_0_0v (by simp) n4267_0_0t9
private theorem n4267_0_0j4 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4267_valid endpointValue4268_valid endpointPass4267_4
private theorem n4267_0_0j10 : SpanFeatureComponent (atomOwner ⟨4267,by decide⟩) 127 (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4267_valid endpointValue4268_valid endpointPass4267_10
theorem atomReplay4267 : Numerics.SpanFeatureBounds (atomOwner ⟨4267,by decide⟩) (atomSpan ⟨4267,by decide⟩) (atomLeft ⟨4267,by decide⟩) (atomRight ⟨4267,by decide⟩) := by
  have hs : atomSpan ⟨4267,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4267,by decide⟩ = (⟨28770286823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4267,by decide⟩ = (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4267_0_0j0
  · exact n4267_0_0j1
  · exact n4267_0_0j2
  · exact n4267_0_0j3
  · exact n4267_0_0j4
  · exact n4267_0_0j5
  · exact n4267_0_0j6
  · exact n4267_0_0j7
  · exact n4267_0_0j8
  · exact n4267_0_0j9
  · exact n4267_0_0j10
private theorem n4268_0_0j0 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t0
private theorem n4268_0_0j1 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t1
private theorem n4268_0_0j2 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t2
private theorem n4268_0_0j3 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t3
private theorem n4268_0_0j5 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t5
private theorem n4268_0_0j6 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4268_0_0v (fun _ => activeSpan127) n4268_0_0t6
private theorem n4268_0_0j7 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t7
private theorem n4268_0_0j8 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t8
private theorem n4268_0_0j9 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4268_0_0v (by simp) n4268_0_0t9
private theorem n4268_0_0j4 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4268_valid endpointValue4269_valid endpointPass4268_4
private theorem n4268_0_0j10 : SpanFeatureComponent (atomOwner ⟨4268,by decide⟩) 127 (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4268_valid endpointValue4269_valid endpointPass4268_10
theorem atomReplay4268 : Numerics.SpanFeatureBounds (atomOwner ⟨4268,by decide⟩) (atomSpan ⟨4268,by decide⟩) (atomLeft ⟨4268,by decide⟩) (atomRight ⟨4268,by decide⟩) := by
  have hs : atomSpan ⟨4268,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4268,by decide⟩ = (⟨719260999,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4268,by decide⟩ = (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4268_0_0j0
  · exact n4268_0_0j1
  · exact n4268_0_0j2
  · exact n4268_0_0j3
  · exact n4268_0_0j4
  · exact n4268_0_0j5
  · exact n4268_0_0j6
  · exact n4268_0_0j7
  · exact n4268_0_0j8
  · exact n4268_0_0j9
  · exact n4268_0_0j10
private theorem n4269_0_0j0 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t0
private theorem n4269_0_0j1 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t1
private theorem n4269_0_0j2 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t2
private theorem n4269_0_0j3 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t3
private theorem n4269_0_0j5 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t5
private theorem n4269_0_0j6 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4269_0_0v (fun _ => activeSpan127) n4269_0_0t6
private theorem n4269_0_0j7 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t7
private theorem n4269_0_0j8 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t8
private theorem n4269_0_0j9 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4269_0_0v (by simp) n4269_0_0t9
private theorem n4269_0_0j4 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4269_valid endpointValue4270_valid endpointPass4269_4
private theorem n4269_0_0j10 : SpanFeatureComponent (atomOwner ⟨4269,by decide⟩) 127 (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) (⟨449542997,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4269_valid endpointValue4270_valid endpointPass4269_10
theorem atomReplay4269 : Numerics.SpanFeatureBounds (atomOwner ⟨4269,by decide⟩) (atomSpan ⟨4269,by decide⟩) (atomLeft ⟨4269,by decide⟩) (atomRight ⟨4269,by decide⟩) := by
  have hs : atomSpan ⟨4269,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4269,by decide⟩ = (⟨1065577591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4269,by decide⟩ = (⟨449542997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4269_0_0j0
  · exact n4269_0_0j1
  · exact n4269_0_0j2
  · exact n4269_0_0j3
  · exact n4269_0_0j4
  · exact n4269_0_0j5
  · exact n4269_0_0j6
  · exact n4269_0_0j7
  · exact n4269_0_0j8
  · exact n4269_0_0j9
  · exact n4269_0_0j10
private theorem n4270_0_0j0 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t0
private theorem n4270_0_0j1 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t1
private theorem n4270_0_0j2 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t2
private theorem n4270_0_0j3 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t3
private theorem n4270_0_0j5 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t5
private theorem n4270_0_0j6 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4270_0_0v (fun _ => activeSpan127) n4270_0_0t6
private theorem n4270_0_0j7 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t7
private theorem n4270_0_0j8 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t8
private theorem n4270_0_0j9 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4270_0_0v (by simp) n4270_0_0t9
private theorem n4270_0_0j4 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4270_valid endpointValue4271_valid endpointPass4270_4
private theorem n4270_0_0j10 : SpanFeatureComponent (atomOwner ⟨4270,by decide⟩) 127 (⟨449542997,707788800,by decide,by decide⟩ : ℚ) (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4270_valid endpointValue4271_valid endpointPass4270_10
theorem atomReplay4270 : Numerics.SpanFeatureBounds (atomOwner ⟨4270,by decide⟩) (atomSpan ⟨4270,by decide⟩) (atomLeft ⟨4270,by decide⟩) (atomRight ⟨4270,by decide⟩) := by
  have hs : atomSpan ⟨4270,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4270,by decide⟩ = (⟨449542997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4270,by decide⟩ = (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4270_0_0j0
  · exact n4270_0_0j1
  · exact n4270_0_0j2
  · exact n4270_0_0j3
  · exact n4270_0_0j4
  · exact n4270_0_0j5
  · exact n4270_0_0j6
  · exact n4270_0_0j7
  · exact n4270_0_0j8
  · exact n4270_0_0j9
  · exact n4270_0_0j10
private theorem n4271_0_0j0 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t0
private theorem n4271_0_0j1 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t1
private theorem n4271_0_0j2 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t2
private theorem n4271_0_0j3 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t3
private theorem n4271_0_0j5 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t5
private theorem n4271_0_0j6 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4271_0_0v (fun _ => activeSpan127) n4271_0_0t6
private theorem n4271_0_0j7 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t7
private theorem n4271_0_0j8 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t8
private theorem n4271_0_0j9 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4271_0_0v (by simp) n4271_0_0t9
private theorem n4271_0_0j4 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4271_valid endpointValue4272_valid endpointPass4271_4
private theorem n4271_0_0j10 : SpanFeatureComponent (atomOwner ⟨4271,by decide⟩) 127 (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) (⟨133199403,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4271_valid endpointValue4272_valid endpointPass4271_10
theorem atomReplay4271 : Numerics.SpanFeatureBounds (atomOwner ⟨4271,by decide⟩) (atomSpan ⟨4271,by decide⟩) (atomLeft ⟨4271,by decide⟩) (atomRight ⟨4271,by decide⟩) := by
  have hs : atomSpan ⟨4271,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4271,by decide⟩ = (⟨28770910507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4271,by decide⟩ = (⟨133199403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4271_0_0j0
  · exact n4271_0_0j1
  · exact n4271_0_0j2
  · exact n4271_0_0j3
  · exact n4271_0_0j4
  · exact n4271_0_0j5
  · exact n4271_0_0j6
  · exact n4271_0_0j7
  · exact n4271_0_0j8
  · exact n4271_0_0j9
  · exact n4271_0_0j10
private theorem n4272_0_0j0 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t0
private theorem n4272_0_0j1 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t1
private theorem n4272_0_0j2 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t2
private theorem n4272_0_0j3 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t3
private theorem n4272_0_0j5 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t5
private theorem n4272_0_0j6 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4272_0_0v (fun _ => activeSpan127) n4272_0_0t6
private theorem n4272_0_0j7 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t7
private theorem n4272_0_0j8 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t8
private theorem n4272_0_0j9 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4272_0_0v (by simp) n4272_0_0t9
private theorem n4272_0_0j4 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4272_valid endpointValue4273_valid endpointPass4272_4
private theorem n4272_0_0j10 : SpanFeatureComponent (atomOwner ⟨4272,by decide⟩) 127 (⟨133199403,209715200,by decide,by decide⟩ : ℚ) (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4272_valid endpointValue4273_valid endpointPass4272_10
theorem atomReplay4272 : Numerics.SpanFeatureBounds (atomOwner ⟨4272,by decide⟩) (atomSpan ⟨4272,by decide⟩) (atomLeft ⟨4272,by decide⟩) (atomRight ⟨4272,by decide⟩) := by
  have hs : atomSpan ⟨4272,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4272,by decide⟩ = (⟨133199403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4272,by decide⟩ = (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4272_0_0j0
  · exact n4272_0_0j1
  · exact n4272_0_0j2
  · exact n4272_0_0j3
  · exact n4272_0_0j4
  · exact n4272_0_0j5
  · exact n4272_0_0j6
  · exact n4272_0_0j7
  · exact n4272_0_0j8
  · exact n4272_0_0j9
  · exact n4272_0_0j10
private theorem n4273_0_0j0 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t0
private theorem n4273_0_0j1 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t1
private theorem n4273_0_0j2 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t2
private theorem n4273_0_0j3 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t3
private theorem n4273_0_0j5 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t5
private theorem n4273_0_0j6 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4273_0_0v (fun _ => activeSpan127) n4273_0_0t6
private theorem n4273_0_0j7 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t7
private theorem n4273_0_0j8 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t8
private theorem n4273_0_0j9 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4273_0_0v (by simp) n4273_0_0t9
private theorem n4273_0_0j4 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4273_valid endpointValue4274_valid endpointPass4273_4
private theorem n4273_0_0j10 : SpanFeatureComponent (atomOwner ⟨4273,by decide⟩) 127 (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) (⟨7024267,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4273_valid endpointValue4274_valid endpointPass4273_10
theorem atomReplay4273 : Numerics.SpanFeatureBounds (atomOwner ⟨4273,by decide⟩) (atomSpan ⟨4273,by decide⟩) (atomLeft ⟨4273,by decide⟩) (atomRight ⟨4273,by decide⟩) := by
  have hs : atomSpan ⟨4273,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4273,by decide⟩ = (⟨1150849337,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4273,by decide⟩ = (⟨7024267,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4273_0_0j0
  · exact n4273_0_0j1
  · exact n4273_0_0j2
  · exact n4273_0_0j3
  · exact n4273_0_0j4
  · exact n4273_0_0j5
  · exact n4273_0_0j6
  · exact n4273_0_0j7
  · exact n4273_0_0j8
  · exact n4273_0_0j9
  · exact n4273_0_0j10
private theorem n4274_0_0j0 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t0
private theorem n4274_0_0j1 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t1
private theorem n4274_0_0j2 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t2
private theorem n4274_0_0j3 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t3
private theorem n4274_0_0j5 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t5
private theorem n4274_0_0j6 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4274_0_0v (fun _ => activeSpan127) n4274_0_0t6
private theorem n4274_0_0j7 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t7
private theorem n4274_0_0j8 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t8
private theorem n4274_0_0j9 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4274_0_0v (by simp) n4274_0_0t9
private theorem n4274_0_0j4 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4274_valid endpointValue4275_valid endpointPass4274_4
private theorem n4274_0_0j10 : SpanFeatureComponent (atomOwner ⟨4274,by decide⟩) 127 (⟨7024267,11059200,by decide,by decide⟩ : ℚ) (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4274_valid endpointValue4275_valid endpointPass4274_10
theorem atomReplay4274 : Numerics.SpanFeatureBounds (atomOwner ⟨4274,by decide⟩) (atomSpan ⟨4274,by decide⟩) (atomLeft ⟨4274,by decide⟩) (atomRight ⟨4274,by decide⟩) := by
  have hs : atomSpan ⟨4274,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4274,by decide⟩ = (⟨7024267,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4274,by decide⟩ = (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4274_0_0j0
  · exact n4274_0_0j1
  · exact n4274_0_0j2
  · exact n4274_0_0j3
  · exact n4274_0_0j4
  · exact n4274_0_0j5
  · exact n4274_0_0j6
  · exact n4274_0_0j7
  · exact n4274_0_0j8
  · exact n4274_0_0j9
  · exact n4274_0_0j10
private theorem n4275_0_0j0 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t0
private theorem n4275_0_0j1 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t1
private theorem n4275_0_0j2 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t2
private theorem n4275_0_0j3 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t3
private theorem n4275_0_0j5 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t5
private theorem n4275_0_0j6 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4275_0_0v (fun _ => activeSpan127) n4275_0_0t6
private theorem n4275_0_0j7 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t7
private theorem n4275_0_0j8 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t8
private theorem n4275_0_0j9 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4275_0_0v (by simp) n4275_0_0t9
private theorem n4275_0_0j4 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4275_valid endpointValue4276_valid endpointPass4275_4
private theorem n4275_0_0j10 : SpanFeatureComponent (atomOwner ⟨4275,by decide⟩) 127 (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4275_valid endpointValue4276_valid endpointPass4275_10
theorem atomReplay4275 : Numerics.SpanFeatureBounds (atomOwner ⟨4275,by decide⟩) (atomSpan ⟨4275,by decide⟩) (atomLeft ⟨4275,by decide⟩) (atomRight ⟨4275,by decide⟩) := by
  have hs : atomSpan ⟨4275,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4275,by decide⟩ = (⟨1065613469,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4275,by decide⟩ = (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4275_0_0j0
  · exact n4275_0_0j1
  · exact n4275_0_0j2
  · exact n4275_0_0j3
  · exact n4275_0_0j4
  · exact n4275_0_0j5
  · exact n4275_0_0j6
  · exact n4275_0_0j7
  · exact n4275_0_0j8
  · exact n4275_0_0j9
  · exact n4275_0_0j10
private theorem n4276_0_0j0 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t0
private theorem n4276_0_0j1 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t1
private theorem n4276_0_0j2 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t2
private theorem n4276_0_0j3 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t3
private theorem n4276_0_0j5 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t5
private theorem n4276_0_0j6 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4276_0_0v (fun _ => activeSpan127) n4276_0_0t6
private theorem n4276_0_0j7 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t7
private theorem n4276_0_0j8 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t8
private theorem n4276_0_0j9 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4276_0_0v (by simp) n4276_0_0t9
private theorem n4276_0_0j4 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4276_valid endpointValue4277_valid endpointPass4276_4
private theorem n4276_0_0j10 : SpanFeatureComponent (atomOwner ⟨4276,by decide⟩) 127 (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4276_valid endpointValue4277_valid endpointPass4276_10
theorem atomReplay4276 : Numerics.SpanFeatureBounds (atomOwner ⟨4276,by decide⟩) (atomSpan ⟨4276,by decide⟩) (atomLeft ⟨4276,by decide⟩) (atomRight ⟨4276,by decide⟩) := by
  have hs : atomSpan ⟨4276,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4276,by decide⟩ = (⟨3596466439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4276,by decide⟩ = (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4276_0_0j0
  · exact n4276_0_0j1
  · exact n4276_0_0j2
  · exact n4276_0_0j3
  · exact n4276_0_0j4
  · exact n4276_0_0j5
  · exact n4276_0_0j6
  · exact n4276_0_0j7
  · exact n4276_0_0j8
  · exact n4276_0_0j9
  · exact n4276_0_0j10
private theorem n4277_0_0j0 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t0
private theorem n4277_0_0j1 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t1
private theorem n4277_0_0j2 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t2
private theorem n4277_0_0j3 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t3
private theorem n4277_0_0j5 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t5
private theorem n4277_0_0j6 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4277_0_0v (fun _ => activeSpan127) n4277_0_0t6
private theorem n4277_0_0j7 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t7
private theorem n4277_0_0j8 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t8
private theorem n4277_0_0j9 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4277_0_0v (by simp) n4277_0_0t9
private theorem n4277_0_0j4 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4277_valid endpointValue4278_valid endpointPass4277_4
private theorem n4277_0_0j10 : SpanFeatureComponent (atomOwner ⟨4277,by decide⟩) 127 (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) (⟨3330101,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4277_valid endpointValue4278_valid endpointPass4277_10
theorem atomReplay4277 : Numerics.SpanFeatureBounds (atomOwner ⟨4277,by decide⟩) (atomSpan ⟨4277,by decide⟩) (atomLeft ⟨4277,by decide⟩) (atomRight ⟨4277,by decide⟩) := by
  have hs : atomSpan ⟨4277,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4277,by decide⟩ = (⟨28771901173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4277,by decide⟩ = (⟨3330101,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4277_0_0j0
  · exact n4277_0_0j1
  · exact n4277_0_0j2
  · exact n4277_0_0j3
  · exact n4277_0_0j4
  · exact n4277_0_0j5
  · exact n4277_0_0j6
  · exact n4277_0_0j7
  · exact n4277_0_0j8
  · exact n4277_0_0j9
  · exact n4277_0_0j10
private theorem n4278_0_0j0 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t0
private theorem n4278_0_0j1 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t1
private theorem n4278_0_0j2 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t2
private theorem n4278_0_0j3 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t3
private theorem n4278_0_0j5 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t5
private theorem n4278_0_0j6 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4278_0_0v (fun _ => activeSpan127) n4278_0_0t6
private theorem n4278_0_0j7 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t7
private theorem n4278_0_0j8 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t8
private theorem n4278_0_0j9 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4278_0_0v (by simp) n4278_0_0t9
private theorem n4278_0_0j4 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4278_valid endpointValue4279_valid endpointPass4278_4
private theorem n4278_0_0j10 : SpanFeatureComponent (atomOwner ⟨4278,by decide⟩) 127 (⟨3330101,5242880,by decide,by decide⟩ : ℚ) (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4278_valid endpointValue4279_valid endpointPass4278_10
theorem atomReplay4278 : Numerics.SpanFeatureBounds (atomOwner ⟨4278,by decide⟩) (atomSpan ⟨4278,by decide⟩) (atomLeft ⟨4278,by decide⟩) (atomRight ⟨4278,by decide⟩) := by
  have hs : atomSpan ⟨4278,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4278,by decide⟩ = (⟨3330101,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4278,by decide⟩ = (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4278_0_0j0
  · exact n4278_0_0j1
  · exact n4278_0_0j2
  · exact n4278_0_0j3
  · exact n4278_0_0j4
  · exact n4278_0_0j5
  · exact n4278_0_0j6
  · exact n4278_0_0j7
  · exact n4278_0_0j8
  · exact n4278_0_0j9
  · exact n4278_0_0j10
private theorem n4279_0_0j0 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t0
private theorem n4279_0_0j1 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t1
private theorem n4279_0_0j2 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t2
private theorem n4279_0_0j3 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t3
private theorem n4279_0_0j5 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t5
private theorem n4279_0_0j6 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4279_0_0v (fun _ => activeSpan127) n4279_0_0t6
private theorem n4279_0_0j7 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t7
private theorem n4279_0_0j8 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t8
private theorem n4279_0_0j9 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4279_0_0v (by simp) n4279_0_0t9
private theorem n4279_0_0j4 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4279_valid endpointValue4280_valid endpointPass4279_4
private theorem n4279_0_0j10 : SpanFeatureComponent (atomOwner ⟨4279,by decide⟩) 127 (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4279_valid endpointValue4280_valid endpointPass4279_10
theorem atomReplay4279 : Numerics.SpanFeatureBounds (atomOwner ⟨4279,by decide⟩) (atomSpan ⟨4279,by decide⟩) (atomLeft ⟨4279,by decide⟩) (atomRight ⟨4279,by decide⟩) := by
  have hs : atomSpan ⟨4279,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4279,by decide⟩ = (⟨28772245907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4279,by decide⟩ = (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4279_0_0j0
  · exact n4279_0_0j1
  · exact n4279_0_0j2
  · exact n4279_0_0j3
  · exact n4279_0_0j4
  · exact n4279_0_0j5
  · exact n4279_0_0j6
  · exact n4279_0_0j7
  · exact n4279_0_0j8
  · exact n4279_0_0j9
  · exact n4279_0_0j10
private theorem n4280_0_0j0 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t0
private theorem n4280_0_0j1 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t1
private theorem n4280_0_0j2 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t2
private theorem n4280_0_0j3 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t3
private theorem n4280_0_0j5 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t5
private theorem n4280_0_0j6 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4280_0_0v (fun _ => activeSpan127) n4280_0_0t6
private theorem n4280_0_0j7 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t7
private theorem n4280_0_0j8 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t8
private theorem n4280_0_0j9 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4280_0_0v (by simp) n4280_0_0t9
private theorem n4280_0_0j4 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4280_valid endpointValue4281_valid endpointPass4280_4
private theorem n4280_0_0j10 : SpanFeatureComponent (atomOwner ⟨4280,by decide⟩) 127 (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4280_valid endpointValue4281_valid endpointPass4280_10
theorem atomReplay4280 : Numerics.SpanFeatureBounds (atomOwner ⟨4280,by decide⟩) (atomSpan ⟨4280,by decide⟩) (atomLeft ⟨4280,by decide⟩) (atomRight ⟨4280,by decide⟩) := by
  have hs : atomSpan ⟨4280,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4280,by decide⟩ = (⟨3596552621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4280,by decide⟩ = (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4280_0_0j0
  · exact n4280_0_0j1
  · exact n4280_0_0j2
  · exact n4280_0_0j3
  · exact n4280_0_0j4
  · exact n4280_0_0j5
  · exact n4280_0_0j6
  · exact n4280_0_0j7
  · exact n4280_0_0j8
  · exact n4280_0_0j9
  · exact n4280_0_0j10
private theorem n4281_0_0j0 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t0
private theorem n4281_0_0j1 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t1
private theorem n4281_0_0j2 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t2
private theorem n4281_0_0j3 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t3
private theorem n4281_0_0j5 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t5
private theorem n4281_0_0j6 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4281_0_0v (fun _ => activeSpan127) n4281_0_0t6
private theorem n4281_0_0j7 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t7
private theorem n4281_0_0j8 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t8
private theorem n4281_0_0j9 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4281_0_0v (by simp) n4281_0_0t9
private theorem n4281_0_0j4 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4281_valid endpointValue4282_valid endpointPass4281_4
private theorem n4281_0_0j10 : SpanFeatureComponent (atomOwner ⟨4281,by decide⟩) 127 (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) (⟨56196829,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4281_valid endpointValue4282_valid endpointPass4281_10
theorem atomReplay4281 : Numerics.SpanFeatureBounds (atomOwner ⟨4281,by decide⟩) (atomSpan ⟨4281,by decide⟩) (atomLeft ⟨4281,by decide⟩) (atomRight ⟨4281,by decide⟩) := by
  have hs : atomSpan ⟨4281,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4281,by decide⟩ = (⟨1065651771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4281,by decide⟩ = (⟨56196829,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4281_0_0j0
  · exact n4281_0_0j1
  · exact n4281_0_0j2
  · exact n4281_0_0j3
  · exact n4281_0_0j4
  · exact n4281_0_0j5
  · exact n4281_0_0j6
  · exact n4281_0_0j7
  · exact n4281_0_0j8
  · exact n4281_0_0j9
  · exact n4281_0_0j10
private theorem n4282_0_0j0 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t0
private theorem n4282_0_0j1 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t1
private theorem n4282_0_0j2 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t2
private theorem n4282_0_0j3 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t3
private theorem n4282_0_0j5 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t5
private theorem n4282_0_0j6 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4282_0_0v (fun _ => activeSpan127) n4282_0_0t6
private theorem n4282_0_0j7 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t7
private theorem n4282_0_0j8 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t8
private theorem n4282_0_0j9 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4282_0_0v (by simp) n4282_0_0t9
private theorem n4282_0_0j4 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4282_valid endpointValue4283_valid endpointPass4282_4
private theorem n4282_0_0j10 : SpanFeatureComponent (atomOwner ⟨4282,by decide⟩) 127 (⟨56196829,88473600,by decide,by decide⟩ : ℚ) (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4282_valid endpointValue4283_valid endpointPass4282_10
theorem atomReplay4282 : Numerics.SpanFeatureBounds (atomOwner ⟨4282,by decide⟩) (atomSpan ⟨4282,by decide⟩) (atomLeft ⟨4282,by decide⟩) (atomRight ⟨4282,by decide⟩) := by
  have hs : atomSpan ⟨4282,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4282,by decide⟩ = (⟨56196829,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4282,by decide⟩ = (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4282_0_0j0
  · exact n4282_0_0j1
  · exact n4282_0_0j2
  · exact n4282_0_0j3
  · exact n4282_0_0j4
  · exact n4282_0_0j5
  · exact n4282_0_0j6
  · exact n4282_0_0j7
  · exact n4282_0_0j8
  · exact n4282_0_0j9
  · exact n4282_0_0j10
private theorem n4283_0_0j0 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t0
private theorem n4283_0_0j1 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t1
private theorem n4283_0_0j2 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t2
private theorem n4283_0_0j3 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t3
private theorem n4283_0_0j5 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t5
private theorem n4283_0_0j6 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4283_0_0v (fun _ => activeSpan127) n4283_0_0t6
private theorem n4283_0_0j7 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t7
private theorem n4283_0_0j8 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t8
private theorem n4283_0_0j9 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4283_0_0v (by simp) n4283_0_0t9
private theorem n4283_0_0j4 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4283_valid endpointValue4284_valid endpointPass4283_4
private theorem n4283_0_0j10 : SpanFeatureComponent (atomOwner ⟨4283,by decide⟩) 127 (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) (⟨133208977,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4283_valid endpointValue4284_valid endpointPass4283_10
theorem atomReplay4283 : Numerics.SpanFeatureBounds (atomOwner ⟨4283,by decide⟩) (atomSpan ⟨4283,by decide⟩) (atomLeft ⟨4283,by decide⟩) (atomRight ⟨4283,by decide⟩) := by
  have hs : atomSpan ⟨4283,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4283,by decide⟩ = (⟨5754591371,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4283,by decide⟩ = (⟨133208977,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4283_0_0j0
  · exact n4283_0_0j1
  · exact n4283_0_0j2
  · exact n4283_0_0j3
  · exact n4283_0_0j4
  · exact n4283_0_0j5
  · exact n4283_0_0j6
  · exact n4283_0_0j7
  · exact n4283_0_0j8
  · exact n4283_0_0j9
  · exact n4283_0_0j10
private theorem n4284_0_0j0 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t0
private theorem n4284_0_0j1 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t1
private theorem n4284_0_0j2 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t2
private theorem n4284_0_0j3 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t3
private theorem n4284_0_0j5 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t5
private theorem n4284_0_0j6 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4284_0_0v (fun _ => activeSpan127) n4284_0_0t6
private theorem n4284_0_0j7 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t7
private theorem n4284_0_0j8 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t8
private theorem n4284_0_0j9 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4284_0_0v (by simp) n4284_0_0t9
private theorem n4284_0_0j4 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4284_valid endpointValue4285_valid endpointPass4284_4
private theorem n4284_0_0j10 : SpanFeatureComponent (atomOwner ⟨4284,by decide⟩) 127 (⟨133208977,209715200,by decide,by decide⟩ : ℚ) (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4284_valid endpointValue4285_valid endpointPass4284_10
theorem atomReplay4284 : Numerics.SpanFeatureBounds (atomOwner ⟨4284,by decide⟩) (atomSpan ⟨4284,by decide⟩) (atomLeft ⟨4284,by decide⟩) (atomRight ⟨4284,by decide⟩) := by
  have hs : atomSpan ⟨4284,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4284,by decide⟩ = (⟨133208977,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4284,by decide⟩ = (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4284_0_0j0
  · exact n4284_0_0j1
  · exact n4284_0_0j2
  · exact n4284_0_0j3
  · exact n4284_0_0j4
  · exact n4284_0_0j5
  · exact n4284_0_0j6
  · exact n4284_0_0j7
  · exact n4284_0_0j8
  · exact n4284_0_0j9
  · exact n4284_0_0j10
private theorem n4285_0_0j0 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t0
private theorem n4285_0_0j1 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t1
private theorem n4285_0_0j2 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t2
private theorem n4285_0_0j3 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t3
private theorem n4285_0_0j5 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t5
private theorem n4285_0_0j6 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4285_0_0v (fun _ => activeSpan127) n4285_0_0t6
private theorem n4285_0_0j7 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t7
private theorem n4285_0_0j8 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t8
private theorem n4285_0_0j9 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4285_0_0v (by simp) n4285_0_0t9
private theorem n4285_0_0j4 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4285_valid endpointValue4286_valid endpointPass4285_4
private theorem n4285_0_0j10 : SpanFeatureComponent (atomOwner ⟨4285,by decide⟩) 127 (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) (⟨449586073,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4285_valid endpointValue4286_valid endpointPass4285_10
theorem atomReplay4285 : Numerics.SpanFeatureBounds (atomOwner ⟨4285,by decide⟩) (atomSpan ⟨4285,by decide⟩) (atomLeft ⟨4285,by decide⟩) (atomRight ⟨4285,by decide⟩) := by
  have hs : atomSpan ⟨4285,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4285,by decide⟩ = (⟨28773322973,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4285,by decide⟩ = (⟨449586073,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4285_0_0j0
  · exact n4285_0_0j1
  · exact n4285_0_0j2
  · exact n4285_0_0j3
  · exact n4285_0_0j4
  · exact n4285_0_0j5
  · exact n4285_0_0j6
  · exact n4285_0_0j7
  · exact n4285_0_0j8
  · exact n4285_0_0j9
  · exact n4285_0_0j10
private theorem n4286_0_0j0 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t0
private theorem n4286_0_0j1 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t1
private theorem n4286_0_0j2 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t2
private theorem n4286_0_0j3 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t3
private theorem n4286_0_0j5 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t5
private theorem n4286_0_0j6 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4286_0_0v (fun _ => activeSpan127) n4286_0_0t6
private theorem n4286_0_0j7 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t7
private theorem n4286_0_0j8 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t8
private theorem n4286_0_0j9 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4286_0_0v (by simp) n4286_0_0t9
private theorem n4286_0_0j4 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4286_valid endpointValue4287_valid endpointPass4286_4
private theorem n4286_0_0j10 : SpanFeatureComponent (atomOwner ⟨4286,by decide⟩) 127 (⟨449586073,707788800,by decide,by decide⟩ : ℚ) (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4286_valid endpointValue4287_valid endpointPass4286_10
theorem atomReplay4286 : Numerics.SpanFeatureBounds (atomOwner ⟨4286,by decide⟩) (atomSpan ⟨4286,by decide⟩) (atomLeft ⟨4286,by decide⟩) (atomRight ⟨4286,by decide⟩) := by
  have hs : atomSpan ⟨4286,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4286,by decide⟩ = (⟨449586073,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4286,by decide⟩ = (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4286_0_0j0
  · exact n4286_0_0j1
  · exact n4286_0_0j2
  · exact n4286_0_0j3
  · exact n4286_0_0j4
  · exact n4286_0_0j5
  · exact n4286_0_0j6
  · exact n4286_0_0j7
  · exact n4286_0_0j8
  · exact n4286_0_0j9
  · exact n4286_0_0j10
private theorem n4287_0_0j0 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t0
private theorem n4287_0_0j1 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t1
private theorem n4287_0_0j2 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t2
private theorem n4287_0_0j3 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t3
private theorem n4287_0_0j5 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t5
private theorem n4287_0_0j6 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4287_0_0v (fun _ => activeSpan127) n4287_0_0t6
private theorem n4287_0_0j7 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t7
private theorem n4287_0_0j8 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t8
private theorem n4287_0_0j9 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4287_0_0v (by simp) n4287_0_0t9
private theorem n4287_0_0j4 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4287_valid endpointValue4288_valid endpointPass4287_4
private theorem n4287_0_0j10 : SpanFeatureComponent (atomOwner ⟨4287,by decide⟩) 127 (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4287_valid endpointValue4288_valid endpointPass4287_10
theorem atomReplay4287 : Numerics.SpanFeatureBounds (atomOwner ⟨4287,by decide⟩) (atomSpan ⟨4287,by decide⟩) (atomLeft ⟨4287,by decide⟩) (atomRight ⟨4287,by decide⟩) := by
  have hs : atomSpan ⟨4287,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4287,by decide⟩ = (⟨1065692449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4287,by decide⟩ = (⟨719347133,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4287_0_0j0
  · exact n4287_0_0j1
  · exact n4287_0_0j2
  · exact n4287_0_0j3
  · exact n4287_0_0j4
  · exact n4287_0_0j5
  · exact n4287_0_0j6
  · exact n4287_0_0j7
  · exact n4287_0_0j8
  · exact n4287_0_0j9
  · exact n4287_0_0j10

theorem replayPart133 : CoversIndices AtomReplayed 4256 4288 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4256 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4256
  · intro h
    exact atomReplay4257
  · intro h
    exact atomReplay4258
  · intro h
    exact atomReplay4259
  · intro h
    exact atomReplay4260
  · intro h
    exact atomReplay4261
  · intro h
    exact atomReplay4262
  · intro h
    exact atomReplay4263
  · intro h
    exact atomReplay4264
  · intro h
    exact atomReplay4265
  · intro h
    exact atomReplay4266
  · intro h
    exact atomReplay4267
  · intro h
    exact atomReplay4268
  · intro h
    exact atomReplay4269
  · intro h
    exact atomReplay4270
  · intro h
    exact atomReplay4271
  · intro h
    exact atomReplay4272
  · intro h
    exact atomReplay4273
  · intro h
    exact atomReplay4274
  · intro h
    exact atomReplay4275
  · intro h
    exact atomReplay4276
  · intro h
    exact atomReplay4277
  · intro h
    exact atomReplay4278
  · intro h
    exact atomReplay4279
  · intro h
    exact atomReplay4280
  · intro h
    exact atomReplay4281
  · intro h
    exact atomReplay4282
  · intro h
    exact atomReplay4283
  · intro h
    exact atomReplay4284
  · intro h
    exact atomReplay4285
  · intro h
    exact atomReplay4286
  · intro h
    exact atomReplay4287
end Frankl.CertificateFeature
