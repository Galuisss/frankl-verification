import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part176
import Frankl.CertificateFeatureReplay.Part174
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5632_0_0j0 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t0
private theorem n5632_0_0j1 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t1
private theorem n5632_0_0j2 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t2
private theorem n5632_0_0j3 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t3
private theorem n5632_0_0j5 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t5
private theorem n5632_0_0j6 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5632_0_0v (fun _ => activeSpan129) n5632_0_0t6
private theorem n5632_0_0j7 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t7
private theorem n5632_0_0j8 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t8
private theorem n5632_0_0j9 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5632_0_0v (by simp) n5632_0_0t9
private theorem n5632_0_0j4 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5632_valid endpointValue5633_valid endpointPass5632_4
private theorem n5632_0_0j10 : SpanFeatureComponent (atomOwner ⟨5632,by decide⟩) 129 (⟨216710689,335544320,by decide,by decide⟩ : ℚ) (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5632_valid endpointValue5633_valid endpointPass5632_10
theorem atomReplay5632 : Numerics.SpanFeatureBounds (atomOwner ⟨5632,by decide⟩) (atomSpan ⟨5632,by decide⟩) (atomLeft ⟨5632,by decide⟩) (atomRight ⟨5632,by decide⟩) := by
  have hs : atomSpan ⟨5632,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5632,by decide⟩ = (⟨216710689,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5632,by decide⟩ = (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5632_0_0j0
  · exact n5632_0_0j1
  · exact n5632_0_0j2
  · exact n5632_0_0j3
  · exact n5632_0_0j4
  · exact n5632_0_0j5
  · exact n5632_0_0j6
  · exact n5632_0_0j7
  · exact n5632_0_0j8
  · exact n5632_0_0j9
  · exact n5632_0_0j10
private theorem n5633_0_0j0 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t0
private theorem n5633_0_0j1 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t1
private theorem n5633_0_0j2 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t2
private theorem n5633_0_0j3 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t3
private theorem n5633_0_0j5 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t5
private theorem n5633_0_0j6 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5633_0_0v (fun _ => activeSpan129) n5633_0_0t6
private theorem n5633_0_0j7 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t7
private theorem n5633_0_0j8 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t8
private theorem n5633_0_0j9 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5633_0_0v (by simp) n5633_0_0t9
private theorem n5633_0_0j4 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5633_valid endpointValue5634_valid endpointPass5633_4
private theorem n5633_0_0j10 : SpanFeatureComponent (atomOwner ⟨5633,by decide⟩) 129 (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5633_valid endpointValue5634_valid endpointPass5633_10
theorem atomReplay5633 : Numerics.SpanFeatureBounds (atomOwner ⟨5633,by decide⟩) (atomSpan ⟨5633,by decide⟩) (atomLeft ⟨5633,by decide⟩) (atomRight ⟨5633,by decide⟩) := by
  have hs : atomSpan ⟨5633,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5633,by decide⟩ = (⟨3657035683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5633,by decide⟩ = (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5633_0_0j0
  · exact n5633_0_0j1
  · exact n5633_0_0j2
  · exact n5633_0_0j3
  · exact n5633_0_0j4
  · exact n5633_0_0j5
  · exact n5633_0_0j6
  · exact n5633_0_0j7
  · exact n5633_0_0j8
  · exact n5633_0_0j9
  · exact n5633_0_0j10
private theorem n5634_0_0j0 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t0
private theorem n5634_0_0j1 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t1
private theorem n5634_0_0j2 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t2
private theorem n5634_0_0j3 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t3
private theorem n5634_0_0j5 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t5
private theorem n5634_0_0j6 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5634_0_0v (fun _ => activeSpan129) n5634_0_0t6
private theorem n5634_0_0j7 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t7
private theorem n5634_0_0j8 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t8
private theorem n5634_0_0j9 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5634_0_0v (by simp) n5634_0_0t9
private theorem n5634_0_0j4 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5634_valid endpointValue5635_valid endpointPass5634_4
private theorem n5634_0_0j10 : SpanFeatureComponent (atomOwner ⟨5634,by decide⟩) 129 (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) (⟨16931119,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5634_valid endpointValue5635_valid endpointPass5634_10
theorem atomReplay5634 : Numerics.SpanFeatureBounds (atomOwner ⟨5634,by decide⟩) (atomSpan ⟨5634,by decide⟩) (atomLeft ⟨5634,by decide⟩) (atomRight ⟨5634,by decide⟩) := by
  have hs : atomSpan ⟨5634,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5634,by decide⟩ = (⟨5851325801,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5634,by decide⟩ = (⟨16931119,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5634_0_0j0
  · exact n5634_0_0j1
  · exact n5634_0_0j2
  · exact n5634_0_0j3
  · exact n5634_0_0j4
  · exact n5634_0_0j5
  · exact n5634_0_0j6
  · exact n5634_0_0j7
  · exact n5634_0_0j8
  · exact n5634_0_0j9
  · exact n5634_0_0j10
private theorem n5635_0_0j0 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t0
private theorem n5635_0_0j1 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t1
private theorem n5635_0_0j2 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t2
private theorem n5635_0_0j3 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t3
private theorem n5635_0_0j5 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t5
private theorem n5635_0_0j6 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5635_0_0v (fun _ => activeSpan129) n5635_0_0t6
private theorem n5635_0_0j7 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t7
private theorem n5635_0_0j8 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t8
private theorem n5635_0_0j9 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5635_0_0v (by simp) n5635_0_0t9
private theorem n5635_0_0j4 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5635_valid endpointValue5636_valid endpointPass5635_4
private theorem n5635_0_0j10 : SpanFeatureComponent (atomOwner ⟨5635,by decide⟩) 129 (⟨16931119,26214400,by decide,by decide⟩ : ℚ) (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5635_valid endpointValue5636_valid endpointPass5635_10
theorem atomReplay5635 : Numerics.SpanFeatureBounds (atomOwner ⟨5635,by decide⟩) (atomSpan ⟨5635,by decide⟩) (atomLeft ⟨5635,by decide⟩) (atomRight ⟨5635,by decide⟩) := by
  have hs : atomSpan ⟨5635,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5635,by decide⟩ = (⟨16931119,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5635,by decide⟩ = (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5635_0_0j0
  · exact n5635_0_0j1
  · exact n5635_0_0j2
  · exact n5635_0_0j3
  · exact n5635_0_0j4
  · exact n5635_0_0j5
  · exact n5635_0_0j6
  · exact n5635_0_0j7
  · exact n5635_0_0j8
  · exact n5635_0_0j9
  · exact n5635_0_0j10
private theorem n5636_0_0j0 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t0
private theorem n5636_0_0j1 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t1
private theorem n5636_0_0j2 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t2
private theorem n5636_0_0j3 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t3
private theorem n5636_0_0j5 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t5
private theorem n5636_0_0j6 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5636_0_0v (fun _ => activeSpan129) n5636_0_0t6
private theorem n5636_0_0j7 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t7
private theorem n5636_0_0j8 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t8
private theorem n5636_0_0j9 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5636_0_0v (by simp) n5636_0_0t9
private theorem n5636_0_0j4 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5636_valid endpointValue5637_valid endpointPass5636_4
private theorem n5636_0_0j10 : SpanFeatureComponent (atomOwner ⟨5636,by decide⟩) 129 (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5636_valid endpointValue5637_valid endpointPass5636_10
theorem atomReplay5636 : Numerics.SpanFeatureBounds (atomOwner ⟨5636,by decide⟩) (atomSpan ⟨5636,by decide⟩) (atomLeft ⟨5636,by decide⟩) (atomRight ⟨5636,by decide⟩) := by
  have hs : atomSpan ⟨5636,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5636,by decide⟩ = (⟨29257319339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5636,by decide⟩ = (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5636_0_0j0
  · exact n5636_0_0j1
  · exact n5636_0_0j2
  · exact n5636_0_0j3
  · exact n5636_0_0j4
  · exact n5636_0_0j5
  · exact n5636_0_0j6
  · exact n5636_0_0j7
  · exact n5636_0_0j8
  · exact n5636_0_0j9
  · exact n5636_0_0j10
private theorem n5637_0_0j0 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t0
private theorem n5637_0_0j1 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t1
private theorem n5637_0_0j2 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t2
private theorem n5637_0_0j3 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t3
private theorem n5637_0_0j5 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t5
private theorem n5637_0_0j6 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5637_0_0v (fun _ => activeSpan129) n5637_0_0t6
private theorem n5637_0_0j7 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t7
private theorem n5637_0_0j8 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t8
private theorem n5637_0_0j9 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5637_0_0v (by simp) n5637_0_0t9
private theorem n5637_0_0j4 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5637_valid endpointValue5638_valid endpointPass5637_4
private theorem n5637_0_0j10 : SpanFeatureComponent (atomOwner ⟨5637,by decide⟩) 129 (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5637_valid endpointValue5638_valid endpointPass5637_10
theorem atomReplay5637 : Numerics.SpanFeatureBounds (atomOwner ⟨5637,by decide⟩) (atomSpan ⟨5637,by decide⟩) (atomLeft ⟨5637,by decide⟩) (atomRight ⟨5637,by decide⟩) := by
  have hs : atomSpan ⟨5637,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5637,by decide⟩ = (⟨731441653,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5637,by decide⟩ = (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5637_0_0j0
  · exact n5637_0_0j1
  · exact n5637_0_0j2
  · exact n5637_0_0j3
  · exact n5637_0_0j4
  · exact n5637_0_0j5
  · exact n5637_0_0j6
  · exact n5637_0_0j7
  · exact n5637_0_0j8
  · exact n5637_0_0j9
  · exact n5637_0_0j10
private theorem n5638_0_0j0 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t0
private theorem n5638_0_0j1 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t1
private theorem n5638_0_0j2 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t2
private theorem n5638_0_0j3 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t3
private theorem n5638_0_0j5 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t5
private theorem n5638_0_0j6 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5638_0_0v (fun _ => activeSpan129) n5638_0_0t6
private theorem n5638_0_0j7 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t7
private theorem n5638_0_0j8 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t8
private theorem n5638_0_0j9 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5638_0_0v (by simp) n5638_0_0t9
private theorem n5638_0_0j4 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5638_valid endpointValue5639_valid endpointPass5638_4
private theorem n5638_0_0j10 : SpanFeatureComponent (atomOwner ⟨5638,by decide⟩) 129 (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) (⟨1428631,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5638_valid endpointValue5639_valid endpointPass5638_10
theorem atomReplay5638 : Numerics.SpanFeatureBounds (atomOwner ⟨5638,by decide⟩) (atomSpan ⟨5638,by decide⟩) (atomLeft ⟨5638,by decide⟩) (atomRight ⟨5638,by decide⟩) := by
  have hs : atomSpan ⟨5638,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5638,by decide⟩ = (⟨1083630147,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5638,by decide⟩ = (⟨1428631,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5638_0_0j0
  · exact n5638_0_0j1
  · exact n5638_0_0j2
  · exact n5638_0_0j3
  · exact n5638_0_0j4
  · exact n5638_0_0j5
  · exact n5638_0_0j6
  · exact n5638_0_0j7
  · exact n5638_0_0j8
  · exact n5638_0_0j9
  · exact n5638_0_0j10
private theorem n5639_0_0j0 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t0
private theorem n5639_0_0j1 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t1
private theorem n5639_0_0j2 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t2
private theorem n5639_0_0j3 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t3
private theorem n5639_0_0j5 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t5
private theorem n5639_0_0j6 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5639_0_0v (fun _ => activeSpan129) n5639_0_0t6
private theorem n5639_0_0j7 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t7
private theorem n5639_0_0j8 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t8
private theorem n5639_0_0j9 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5639_0_0v (by simp) n5639_0_0t9
private theorem n5639_0_0j4 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5639_valid endpointValue5640_valid endpointPass5639_4
private theorem n5639_0_0j10 : SpanFeatureComponent (atomOwner ⟨5639,by decide⟩) 129 (⟨1428631,2211840,by decide,by decide⟩ : ℚ) (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5639_valid endpointValue5640_valid endpointPass5639_10
theorem atomReplay5639 : Numerics.SpanFeatureBounds (atomOwner ⟨5639,by decide⟩) (atomSpan ⟨5639,by decide⟩) (atomLeft ⟨5639,by decide⟩) (atomRight ⟨5639,by decide⟩) := by
  have hs : atomSpan ⟨5639,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5639,by decide⟩ = (⟨1428631,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5639,by decide⟩ = (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5639_0_0j0
  · exact n5639_0_0j1
  · exact n5639_0_0j2
  · exact n5639_0_0j3
  · exact n5639_0_0j4
  · exact n5639_0_0j5
  · exact n5639_0_0j6
  · exact n5639_0_0j7
  · exact n5639_0_0j8
  · exact n5639_0_0j9
  · exact n5639_0_0j10
private theorem n5640_0_0j0 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t0
private theorem n5640_0_0j1 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t1
private theorem n5640_0_0j2 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t2
private theorem n5640_0_0j3 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t3
private theorem n5640_0_0j5 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t5
private theorem n5640_0_0j6 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5640_0_0v (fun _ => activeSpan129) n5640_0_0t6
private theorem n5640_0_0j7 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t7
private theorem n5640_0_0j8 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t8
private theorem n5640_0_0j9 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5640_0_0v (by simp) n5640_0_0t9
private theorem n5640_0_0j4 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5640_valid endpointValue5641_valid endpointPass5640_4
private theorem n5640_0_0j10 : SpanFeatureComponent (atomOwner ⟨5640,by decide⟩) 129 (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) (⟨135458629,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5640_valid endpointValue5641_valid endpointPass5640_10
theorem atomReplay5640 : Numerics.SpanFeatureBounds (atomOwner ⟨5640,by decide⟩) (atomSpan ⟨5640,by decide⟩) (atomLeft ⟨5640,by decide⟩) (atomRight ⟨5640,by decide⟩) := by
  have hs : atomSpan ⟨5640,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5640,by decide⟩ = (⟨29258712847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5640,by decide⟩ = (⟨135458629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5640_0_0j0
  · exact n5640_0_0j1
  · exact n5640_0_0j2
  · exact n5640_0_0j3
  · exact n5640_0_0j4
  · exact n5640_0_0j5
  · exact n5640_0_0j6
  · exact n5640_0_0j7
  · exact n5640_0_0j8
  · exact n5640_0_0j9
  · exact n5640_0_0j10
private theorem n5641_0_0j0 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t0
private theorem n5641_0_0j1 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t1
private theorem n5641_0_0j2 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t2
private theorem n5641_0_0j3 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t3
private theorem n5641_0_0j5 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t5
private theorem n5641_0_0j6 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5641_0_0v (fun _ => activeSpan129) n5641_0_0t6
private theorem n5641_0_0j7 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t7
private theorem n5641_0_0j8 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t8
private theorem n5641_0_0j9 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5641_0_0v (by simp) n5641_0_0t9
private theorem n5641_0_0j4 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5641_valid endpointValue5642_valid endpointPass5641_4
private theorem n5641_0_0j10 : SpanFeatureComponent (atomOwner ⟨5641,by decide⟩) 129 (⟨135458629,209715200,by decide,by decide⟩ : ℚ) (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5641_valid endpointValue5642_valid endpointPass5641_10
theorem atomReplay5641 : Numerics.SpanFeatureBounds (atomOwner ⟨5641,by decide⟩) (atomSpan ⟨5641,by decide⟩) (atomLeft ⟨5641,by decide⟩) (atomRight ⟨5641,by decide⟩) := by
  have hs : atomSpan ⟨5641,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5641,by decide⟩ = (⟨135458629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5641,by decide⟩ = (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5641_0_0j0
  · exact n5641_0_0j1
  · exact n5641_0_0j2
  · exact n5641_0_0j3
  · exact n5641_0_0j4
  · exact n5641_0_0j5
  · exact n5641_0_0j6
  · exact n5641_0_0j7
  · exact n5641_0_0j8
  · exact n5641_0_0j9
  · exact n5641_0_0j10
private theorem n5642_0_0j0 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t0
private theorem n5642_0_0j1 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t1
private theorem n5642_0_0j2 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t2
private theorem n5642_0_0j3 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t3
private theorem n5642_0_0j5 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t5
private theorem n5642_0_0j6 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5642_0_0v (fun _ => activeSpan129) n5642_0_0t6
private theorem n5642_0_0j7 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t7
private theorem n5642_0_0j8 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t8
private theorem n5642_0_0j9 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5642_0_0v (by simp) n5642_0_0t9
private theorem n5642_0_0j4 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5642_valid endpointValue5643_valid endpointPass5642_4
private theorem n5642_0_0j10 : SpanFeatureComponent (atomOwner ⟨5642,by decide⟩) 129 (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) (⟨457183891,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5642_valid endpointValue5643_valid endpointPass5642_10
theorem atomReplay5642 : Numerics.SpanFeatureBounds (atomOwner ⟨5642,by decide⟩) (atomSpan ⟨5642,by decide⟩) (atomLeft ⟨5642,by decide⟩) (atomRight ⟨5642,by decide⟩) := by
  have hs : atomSpan ⟨5642,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5642,by decide⟩ = (⟨1170376637,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5642,by decide⟩ = (⟨457183891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5642_0_0j0
  · exact n5642_0_0j1
  · exact n5642_0_0j2
  · exact n5642_0_0j3
  · exact n5642_0_0j4
  · exact n5642_0_0j5
  · exact n5642_0_0j6
  · exact n5642_0_0j7
  · exact n5642_0_0j8
  · exact n5642_0_0j9
  · exact n5642_0_0j10
private theorem n5643_0_0j0 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t0
private theorem n5643_0_0j1 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t1
private theorem n5643_0_0j2 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t2
private theorem n5643_0_0j3 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t3
private theorem n5643_0_0j5 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t5
private theorem n5643_0_0j6 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5643_0_0v (fun _ => activeSpan129) n5643_0_0t6
private theorem n5643_0_0j7 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t7
private theorem n5643_0_0j8 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t8
private theorem n5643_0_0j9 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5643_0_0v (by simp) n5643_0_0t9
private theorem n5643_0_0j4 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5643_valid endpointValue5644_valid endpointPass5643_4
private theorem n5643_0_0j10 : SpanFeatureComponent (atomOwner ⟨5643,by decide⟩) 129 (⟨457183891,707788800,by decide,by decide⟩ : ℚ) (⟨216741653,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5643_valid endpointValue5644_valid endpointPass5643_10
theorem atomReplay5643 : Numerics.SpanFeatureBounds (atomOwner ⟨5643,by decide⟩) (atomSpan ⟨5643,by decide⟩) (atomLeft ⟨5643,by decide⟩) (atomRight ⟨5643,by decide⟩) := by
  have hs : atomSpan ⟨5643,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5643,by decide⟩ = (⟨457183891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5643,by decide⟩ = (⟨216741653,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5643_0_0j0
  · exact n5643_0_0j1
  · exact n5643_0_0j2
  · exact n5643_0_0j3
  · exact n5643_0_0j4
  · exact n5643_0_0j5
  · exact n5643_0_0j6
  · exact n5643_0_0j7
  · exact n5643_0_0j8
  · exact n5643_0_0j9
  · exact n5643_0_0j10
private theorem n5644_0_0j0 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t0
private theorem n5644_0_0j1 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t1
private theorem n5644_0_0j2 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t2
private theorem n5644_0_0j3 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t3
private theorem n5644_0_0j5 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t5
private theorem n5644_0_0j6 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5644_0_0v (fun _ => activeSpan129) n5644_0_0t6
private theorem n5644_0_0j7 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t7
private theorem n5644_0_0j8 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t8
private theorem n5644_0_0j9 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5644_0_0v (by simp) n5644_0_0t9
private theorem n5644_0_0j4 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5644_valid endpointValue5645_valid endpointPass5644_4
private theorem n5644_0_0j10 : SpanFeatureComponent (atomOwner ⟨5644,by decide⟩) 129 (⟨216741653,335544320,by decide,by decide⟩ : ℚ) (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5644_valid endpointValue5645_valid endpointPass5644_10
theorem atomReplay5644 : Numerics.SpanFeatureBounds (atomOwner ⟨5644,by decide⟩) (atomSpan ⟨5644,by decide⟩) (atomLeft ⟨5644,by decide⟩) (atomRight ⟨5644,by decide⟩) := by
  have hs : atomSpan ⟨5644,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5644,by decide⟩ = (⟨216741653,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5644,by decide⟩ = (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5644_0_0j0
  · exact n5644_0_0j1
  · exact n5644_0_0j2
  · exact n5644_0_0j3
  · exact n5644_0_0j4
  · exact n5644_0_0j5
  · exact n5644_0_0j6
  · exact n5644_0_0j7
  · exact n5644_0_0j8
  · exact n5644_0_0j9
  · exact n5644_0_0j10
private theorem n5645_0_0j0 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t0
private theorem n5645_0_0j1 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t1
private theorem n5645_0_0j2 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t2
private theorem n5645_0_0j3 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t3
private theorem n5645_0_0j5 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t5
private theorem n5645_0_0j6 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5645_0_0v (fun _ => activeSpan129) n5645_0_0t6
private theorem n5645_0_0j7 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t7
private theorem n5645_0_0j8 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t8
private theorem n5645_0_0j9 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5645_0_0v (by simp) n5645_0_0t9
private theorem n5645_0_0j4 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5645_valid endpointValue5646_valid endpointPass5645_4
private theorem n5645_0_0j10 : SpanFeatureComponent (atomOwner ⟨5645,by decide⟩) 129 (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5645_valid endpointValue5646_valid endpointPass5645_10
theorem atomReplay5645 : Numerics.SpanFeatureBounds (atomOwner ⟨5645,by decide⟩) (atomSpan ⟨5645,by decide⟩) (atomLeft ⟨5645,by decide⟩) (atomRight ⟨5645,by decide⟩) := by
  have hs : atomSpan ⟨5645,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5645,by decide⟩ = (⟨3657559789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5645,by decide⟩ = (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5645_0_0j0
  · exact n5645_0_0j1
  · exact n5645_0_0j2
  · exact n5645_0_0j3
  · exact n5645_0_0j4
  · exact n5645_0_0j5
  · exact n5645_0_0j6
  · exact n5645_0_0j7
  · exact n5645_0_0j8
  · exact n5645_0_0j9
  · exact n5645_0_0j10
private theorem n5646_0_0j0 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t0
private theorem n5646_0_0j1 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t1
private theorem n5646_0_0j2 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t2
private theorem n5646_0_0j3 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t3
private theorem n5646_0_0j5 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t5
private theorem n5646_0_0j6 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5646_0_0v (fun _ => activeSpan129) n5646_0_0t6
private theorem n5646_0_0j7 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t7
private theorem n5646_0_0j8 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t8
private theorem n5646_0_0j9 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5646_0_0v (by simp) n5646_0_0t9
private theorem n5646_0_0j4 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5646_valid endpointValue5647_valid endpointPass5646_4
private theorem n5646_0_0j10 : SpanFeatureComponent (atomOwner ⟨5646,by decide⟩) 129 (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) (⟨423339,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5646_valid endpointValue5647_valid endpointPass5646_10
theorem atomReplay5646 : Numerics.SpanFeatureBounds (atomOwner ⟨5646,by decide⟩) (atomSpan ⟨5646,by decide⟩) (atomLeft ⟨5646,by decide⟩) (atomRight ⟨5646,by decide⟩) := by
  have hs : atomSpan ⟨5646,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5646,by decide⟩ = (⟨29260834489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5646,by decide⟩ = (⟨423339,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5646_0_0j0
  · exact n5646_0_0j1
  · exact n5646_0_0j2
  · exact n5646_0_0j3
  · exact n5646_0_0j4
  · exact n5646_0_0j5
  · exact n5646_0_0j6
  · exact n5646_0_0j7
  · exact n5646_0_0j8
  · exact n5646_0_0j9
  · exact n5646_0_0j10
private theorem n5647_0_0j0 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t0
private theorem n5647_0_0j1 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t1
private theorem n5647_0_0j2 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t2
private theorem n5647_0_0j3 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t3
private theorem n5647_0_0j5 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t5
private theorem n5647_0_0j6 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5647_0_0v (fun _ => activeSpan129) n5647_0_0t6
private theorem n5647_0_0j7 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t7
private theorem n5647_0_0j8 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t8
private theorem n5647_0_0j9 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5647_0_0v (by simp) n5647_0_0t9
private theorem n5647_0_0j4 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5647_valid endpointValue5648_valid endpointPass5647_4
private theorem n5647_0_0j10 : SpanFeatureComponent (atomOwner ⟨5647,by decide⟩) 129 (⟨423339,655360,by decide,by decide⟩ : ℚ) (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5647_valid endpointValue5648_valid endpointPass5647_10
theorem atomReplay5647 : Numerics.SpanFeatureBounds (atomOwner ⟨5647,by decide⟩) (atomSpan ⟨5647,by decide⟩) (atomLeft ⟨5647,by decide⟩) (atomRight ⟨5647,by decide⟩) := by
  have hs : atomSpan ⟨5647,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5647,by decide⟩ = (⟨423339,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5647,by decide⟩ = (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5647_0_0j0
  · exact n5647_0_0j1
  · exact n5647_0_0j2
  · exact n5647_0_0j3
  · exact n5647_0_0j4
  · exact n5647_0_0j5
  · exact n5647_0_0j6
  · exact n5647_0_0j7
  · exact n5647_0_0j8
  · exact n5647_0_0j9
  · exact n5647_0_0j10
private theorem n5648_0_0j0 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t0
private theorem n5648_0_0j1 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t1
private theorem n5648_0_0j2 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t2
private theorem n5648_0_0j3 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t3
private theorem n5648_0_0j5 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t5
private theorem n5648_0_0j6 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5648_0_0v (fun _ => activeSpan129) n5648_0_0t6
private theorem n5648_0_0j7 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t7
private theorem n5648_0_0j8 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t8
private theorem n5648_0_0j9 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5648_0_0v (by simp) n5648_0_0t9
private theorem n5648_0_0j4 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5648_valid endpointValue5649_valid endpointPass5648_4
private theorem n5648_0_0j10 : SpanFeatureComponent (atomOwner ⟨5648,by decide⟩) 129 (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5648_valid endpointValue5649_valid endpointPass5648_10
theorem atomReplay5648 : Numerics.SpanFeatureBounds (atomOwner ⟨5648,by decide⟩) (atomSpan ⟨5648,by decide⟩) (atomLeft ⟨5648,by decide⟩) (atomRight ⟨5648,by decide⟩) := by
  have hs : atomSpan ⟨5648,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5648,by decide⟩ = (⟨29261549879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5648,by decide⟩ = (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5648_0_0j0
  · exact n5648_0_0j1
  · exact n5648_0_0j2
  · exact n5648_0_0j3
  · exact n5648_0_0j4
  · exact n5648_0_0j5
  · exact n5648_0_0j6
  · exact n5648_0_0j7
  · exact n5648_0_0j8
  · exact n5648_0_0j9
  · exact n5648_0_0j10
private theorem n5649_0_0j0 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t0
private theorem n5649_0_0j1 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t1
private theorem n5649_0_0j2 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t2
private theorem n5649_0_0j3 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t3
private theorem n5649_0_0j5 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t5
private theorem n5649_0_0j6 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5649_0_0v (fun _ => activeSpan129) n5649_0_0t6
private theorem n5649_0_0j7 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t7
private theorem n5649_0_0j8 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t8
private theorem n5649_0_0j9 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5649_0_0v (by simp) n5649_0_0t9
private theorem n5649_0_0j4 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5649_valid endpointValue5650_valid endpointPass5649_4
private theorem n5649_0_0j10 : SpanFeatureComponent (atomOwner ⟨5649,by decide⟩) 129 (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5649_valid endpointValue5650_valid endpointPass5649_10
theorem atomReplay5649 : Numerics.SpanFeatureBounds (atomOwner ⟨5649,by decide⟩) (atomSpan ⟨5649,by decide⟩) (atomLeft ⟨5649,by decide⟩) (atomRight ⟨5649,by decide⟩) := by
  have hs : atomSpan ⟨5649,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5649,by decide⟩ = (⟨731547727,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5649,by decide⟩ = (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5649_0_0j0
  · exact n5649_0_0j1
  · exact n5649_0_0j2
  · exact n5649_0_0j3
  · exact n5649_0_0j4
  · exact n5649_0_0j5
  · exact n5649_0_0j6
  · exact n5649_0_0j7
  · exact n5649_0_0j8
  · exact n5649_0_0j9
  · exact n5649_0_0j10
private theorem n5650_0_0j0 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t0
private theorem n5650_0_0j1 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t1
private theorem n5650_0_0j2 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t2
private theorem n5650_0_0j3 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t3
private theorem n5650_0_0j5 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t5
private theorem n5650_0_0j6 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5650_0_0v (fun _ => activeSpan129) n5650_0_0t6
private theorem n5650_0_0j7 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t7
private theorem n5650_0_0j8 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t8
private theorem n5650_0_0j9 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5650_0_0v (by simp) n5650_0_0t9
private theorem n5650_0_0j4 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5650_valid endpointValue5651_valid endpointPass5650_4
private theorem n5650_0_0j10 : SpanFeatureComponent (atomOwner ⟨5650,by decide⟩) 129 (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) (⟨457228601,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5650_valid endpointValue5651_valid endpointPass5650_10
theorem atomReplay5650 : Numerics.SpanFeatureBounds (atomOwner ⟨5650,by decide⟩) (atomSpan ⟨5650,by decide⟩) (atomLeft ⟨5650,by decide⟩) (atomRight ⟨5650,by decide⟩) := by
  have hs : atomSpan ⟨5650,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5650,by decide⟩ = (⟨1083787751,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5650,by decide⟩ = (⟨457228601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5650_0_0j0
  · exact n5650_0_0j1
  · exact n5650_0_0j2
  · exact n5650_0_0j3
  · exact n5650_0_0j4
  · exact n5650_0_0j5
  · exact n5650_0_0j6
  · exact n5650_0_0j7
  · exact n5650_0_0j8
  · exact n5650_0_0j9
  · exact n5650_0_0j10
private theorem n5651_0_0j0 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t0
private theorem n5651_0_0j1 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t1
private theorem n5651_0_0j2 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t2
private theorem n5651_0_0j3 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t3
private theorem n5651_0_0j5 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t5
private theorem n5651_0_0j6 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5651_0_0v (fun _ => activeSpan129) n5651_0_0t6
private theorem n5651_0_0j7 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t7
private theorem n5651_0_0j8 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t8
private theorem n5651_0_0j9 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5651_0_0v (by simp) n5651_0_0t9
private theorem n5651_0_0j4 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5651_valid endpointValue5652_valid endpointPass5651_4
private theorem n5651_0_0j10 : SpanFeatureComponent (atomOwner ⟨5651,by decide⟩) 129 (⟨457228601,707788800,by decide,by decide⟩ : ℚ) (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5651_valid endpointValue5652_valid endpointPass5651_10
theorem atomReplay5651 : Numerics.SpanFeatureBounds (atomOwner ⟨5651,by decide⟩) (atomSpan ⟨5651,by decide⟩) (atomLeft ⟨5651,by decide⟩) (atomRight ⟨5651,by decide⟩) := by
  have hs : atomSpan ⟨5651,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5651,by decide⟩ = (⟨457228601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5651,by decide⟩ = (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5651_0_0j0
  · exact n5651_0_0j1
  · exact n5651_0_0j2
  · exact n5651_0_0j3
  · exact n5651_0_0j4
  · exact n5651_0_0j5
  · exact n5651_0_0j6
  · exact n5651_0_0j7
  · exact n5651_0_0j8
  · exact n5651_0_0j9
  · exact n5651_0_0j10
private theorem n5652_0_0j0 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t0
private theorem n5652_0_0j1 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t1
private theorem n5652_0_0j2 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t2
private theorem n5652_0_0j3 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t3
private theorem n5652_0_0j5 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t5
private theorem n5652_0_0j6 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5652_0_0v (fun _ => activeSpan129) n5652_0_0t6
private theorem n5652_0_0j7 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t7
private theorem n5652_0_0j8 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t8
private theorem n5652_0_0j9 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5652_0_0v (by simp) n5652_0_0t9
private theorem n5652_0_0j4 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5652_valid endpointValue5653_valid endpointPass5652_4
private theorem n5652_0_0j10 : SpanFeatureComponent (atomOwner ⟨5652,by decide⟩) 129 (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) (⟨135478499,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5652_valid endpointValue5653_valid endpointPass5652_10
theorem atomReplay5652 : Numerics.SpanFeatureBounds (atomOwner ⟨5652,by decide⟩) (atomSpan ⟨5652,by decide⟩) (atomLeft ⟨5652,by decide⟩) (atomRight ⟨5652,by decide⟩) := by
  have hs : atomSpan ⟨5652,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5652,by decide⟩ = (⟨5852598527,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5652,by decide⟩ = (⟨135478499,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5652_0_0j0
  · exact n5652_0_0j1
  · exact n5652_0_0j2
  · exact n5652_0_0j3
  · exact n5652_0_0j4
  · exact n5652_0_0j5
  · exact n5652_0_0j6
  · exact n5652_0_0j7
  · exact n5652_0_0j8
  · exact n5652_0_0j9
  · exact n5652_0_0j10
private theorem n5653_0_0j0 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t0
private theorem n5653_0_0j1 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t1
private theorem n5653_0_0j2 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t2
private theorem n5653_0_0j3 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t3
private theorem n5653_0_0j5 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t5
private theorem n5653_0_0j6 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5653_0_0v (fun _ => activeSpan129) n5653_0_0t6
private theorem n5653_0_0j7 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t7
private theorem n5653_0_0j8 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t8
private theorem n5653_0_0j9 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5653_0_0v (by simp) n5653_0_0t9
private theorem n5653_0_0j4 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5653_valid endpointValue5654_valid endpointPass5653_4
private theorem n5653_0_0j10 : SpanFeatureComponent (atomOwner ⟨5653,by decide⟩) 129 (⟨135478499,209715200,by decide,by decide⟩ : ℚ) (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5653_valid endpointValue5654_valid endpointPass5653_10
theorem atomReplay5653 : Numerics.SpanFeatureBounds (atomOwner ⟨5653,by decide⟩) (atomSpan ⟨5653,by decide⟩) (atomLeft ⟨5653,by decide⟩) (atomRight ⟨5653,by decide⟩) := by
  have hs : atomSpan ⟨5653,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5653,by decide⟩ = (⟨135478499,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5653,by decide⟩ = (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5653_0_0j0
  · exact n5653_0_0j1
  · exact n5653_0_0j2
  · exact n5653_0_0j3
  · exact n5653_0_0j4
  · exact n5653_0_0j5
  · exact n5653_0_0j6
  · exact n5653_0_0j7
  · exact n5653_0_0j8
  · exact n5653_0_0j9
  · exact n5653_0_0j10
private theorem n5654_0_0j0 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t0
private theorem n5654_0_0j1 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t1
private theorem n5654_0_0j2 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t2
private theorem n5654_0_0j3 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t3
private theorem n5654_0_0j5 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t5
private theorem n5654_0_0j6 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5654_0_0v (fun _ => activeSpan129) n5654_0_0t6
private theorem n5654_0_0j7 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t7
private theorem n5654_0_0j8 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t8
private theorem n5654_0_0j9 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5654_0_0v (by simp) n5654_0_0t9
private theorem n5654_0_0j4 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5654_valid endpointValue5655_valid endpointPass5654_4
private theorem n5654_0_0j10 : SpanFeatureComponent (atomOwner ⟨5654,by decide⟩) 129 (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) (⟨893069,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5654_valid endpointValue5655_valid endpointPass5654_10
theorem atomReplay5654 : Numerics.SpanFeatureBounds (atomOwner ⟨5654,by decide⟩) (atomSpan ⟨5654,by decide⟩) (atomLeft ⟨5654,by decide⟩) (atomRight ⟨5654,by decide⟩) := by
  have hs : atomSpan ⟨5654,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5654,by decide⟩ = (⟨5852743981,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5654,by decide⟩ = (⟨893069,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5654_0_0j0
  · exact n5654_0_0j1
  · exact n5654_0_0j2
  · exact n5654_0_0j3
  · exact n5654_0_0j4
  · exact n5654_0_0j5
  · exact n5654_0_0j6
  · exact n5654_0_0j7
  · exact n5654_0_0j8
  · exact n5654_0_0j9
  · exact n5654_0_0j10
private theorem n5655_0_0j0 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t0
private theorem n5655_0_0j1 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t1
private theorem n5655_0_0j2 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t2
private theorem n5655_0_0j3 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t3
private theorem n5655_0_0j5 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t5
private theorem n5655_0_0j6 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5655_0_0v (fun _ => activeSpan129) n5655_0_0t6
private theorem n5655_0_0j7 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t7
private theorem n5655_0_0j8 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t8
private theorem n5655_0_0j9 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5655_0_0v (by simp) n5655_0_0t9
private theorem n5655_0_0j4 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5655_valid endpointValue5656_valid endpointPass5655_4
private theorem n5655_0_0j10 : SpanFeatureComponent (atomOwner ⟨5655,by decide⟩) 129 (⟨893069,1382400,by decide,by decide⟩ : ℚ) (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5655_valid endpointValue5656_valid endpointPass5655_10
theorem atomReplay5655 : Numerics.SpanFeatureBounds (atomOwner ⟨5655,by decide⟩) (atomSpan ⟨5655,by decide⟩) (atomLeft ⟨5655,by decide⟩) (atomRight ⟨5655,by decide⟩) := by
  have hs : atomSpan ⟨5655,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5655,by decide⟩ = (⟨893069,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5655,by decide⟩ = (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5655_0_0j0
  · exact n5655_0_0j1
  · exact n5655_0_0j2
  · exact n5655_0_0j3
  · exact n5655_0_0j4
  · exact n5655_0_0j5
  · exact n5655_0_0j6
  · exact n5655_0_0j7
  · exact n5655_0_0j8
  · exact n5655_0_0j9
  · exact n5655_0_0j10
private theorem n5656_0_0j0 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t0
private theorem n5656_0_0j1 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t1
private theorem n5656_0_0j2 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t2
private theorem n5656_0_0j3 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t3
private theorem n5656_0_0j5 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t5
private theorem n5656_0_0j6 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5656_0_0v (fun _ => activeSpan129) n5656_0_0t6
private theorem n5656_0_0j7 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t7
private theorem n5656_0_0j8 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t8
private theorem n5656_0_0j9 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5656_0_0v (by simp) n5656_0_0t9
private theorem n5656_0_0j4 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5656_valid endpointValue5657_valid endpointPass5656_4
private theorem n5656_0_0j10 : SpanFeatureComponent (atomOwner ⟨5656,by decide⟩) 129 (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5656_valid endpointValue5657_valid endpointPass5656_10
theorem atomReplay5656 : Numerics.SpanFeatureBounds (atomOwner ⟨5656,by decide⟩) (atomSpan ⟨5656,by decide⟩) (atomLeft ⟨5656,by decide⟩) (atomRight ⟨5656,by decide⟩) := by
  have hs : atomSpan ⟨5656,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5656,by decide⟩ = (⟨1083868557,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5656,by decide⟩ = (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5656_0_0j0
  · exact n5656_0_0j1
  · exact n5656_0_0j2
  · exact n5656_0_0j3
  · exact n5656_0_0j4
  · exact n5656_0_0j5
  · exact n5656_0_0j6
  · exact n5656_0_0j7
  · exact n5656_0_0j8
  · exact n5656_0_0j9
  · exact n5656_0_0j10
private theorem n5657_0_0j0 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t0
private theorem n5657_0_0j1 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t1
private theorem n5657_0_0j2 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t2
private theorem n5657_0_0j3 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t3
private theorem n5657_0_0j5 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t5
private theorem n5657_0_0j6 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5657_0_0v (fun _ => activeSpan129) n5657_0_0t6
private theorem n5657_0_0j7 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t7
private theorem n5657_0_0j8 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t8
private theorem n5657_0_0j9 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5657_0_0v (by simp) n5657_0_0t9
private theorem n5657_0_0j4 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5657_valid endpointValue5658_valid endpointPass5657_4
private theorem n5657_0_0j10 : SpanFeatureComponent (atomOwner ⟨5657,by decide⟩) 129 (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5657_valid endpointValue5658_valid endpointPass5657_10
theorem atomReplay5657 : Numerics.SpanFeatureBounds (atomOwner ⟨5657,by decide⟩) (atomSpan ⟨5657,by decide⟩) (atomLeft ⟨5657,by decide⟩) (atomRight ⟨5657,by decide⟩) := by
  have hs : atomSpan ⟨5657,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5657,by decide⟩ = (⟨731620451,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5657,by decide⟩ = (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5657_0_0j0
  · exact n5657_0_0j1
  · exact n5657_0_0j2
  · exact n5657_0_0j3
  · exact n5657_0_0j4
  · exact n5657_0_0j5
  · exact n5657_0_0j6
  · exact n5657_0_0j7
  · exact n5657_0_0j8
  · exact n5657_0_0j9
  · exact n5657_0_0j10
private theorem n5658_0_0j0 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t0
private theorem n5658_0_0j1 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t1
private theorem n5658_0_0j2 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t2
private theorem n5658_0_0j3 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t3
private theorem n5658_0_0j5 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t5
private theorem n5658_0_0j6 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5658_0_0v (fun _ => activeSpan129) n5658_0_0t6
private theorem n5658_0_0j7 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t7
private theorem n5658_0_0j8 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t8
private theorem n5658_0_0j9 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5658_0_0v (by simp) n5658_0_0t9
private theorem n5658_0_0j4 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5658_valid endpointValue5659_valid endpointPass5658_4
private theorem n5658_0_0j10 : SpanFeatureComponent (atomOwner ⟨5658,by decide⟩) 129 (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) (⟨3387217,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5658_valid endpointValue5659_valid endpointPass5658_10
theorem atomReplay5658 : Numerics.SpanFeatureBounds (atomOwner ⟨5658,by decide⟩) (atomSpan ⟨5658,by decide⟩) (atomLeft ⟨5658,by decide⟩) (atomRight ⟨5658,by decide⟩) := by
  have hs : atomSpan ⟨5658,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5658,by decide⟩ = (⟨29265185989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5658,by decide⟩ = (⟨3387217,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5658_0_0j0
  · exact n5658_0_0j1
  · exact n5658_0_0j2
  · exact n5658_0_0j3
  · exact n5658_0_0j4
  · exact n5658_0_0j5
  · exact n5658_0_0j6
  · exact n5658_0_0j7
  · exact n5658_0_0j8
  · exact n5658_0_0j9
  · exact n5658_0_0j10
private theorem n5659_0_0j0 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t0
private theorem n5659_0_0j1 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t1
private theorem n5659_0_0j2 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t2
private theorem n5659_0_0j3 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t3
private theorem n5659_0_0j5 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t5
private theorem n5659_0_0j6 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5659_0_0v (fun _ => activeSpan129) n5659_0_0t6
private theorem n5659_0_0j7 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t7
private theorem n5659_0_0j8 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t8
private theorem n5659_0_0j9 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5659_0_0v (by simp) n5659_0_0t9
private theorem n5659_0_0j4 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5659_valid endpointValue5660_valid endpointPass5659_4
private theorem n5659_0_0j10 : SpanFeatureComponent (atomOwner ⟨5659,by decide⟩) 129 (⟨3387217,5242880,by decide,by decide⟩ : ℚ) (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5659_valid endpointValue5660_valid endpointPass5659_10
theorem atomReplay5659 : Numerics.SpanFeatureBounds (atomOwner ⟨5659,by decide⟩) (atomSpan ⟨5659,by decide⟩) (atomLeft ⟨5659,by decide⟩) (atomRight ⟨5659,by decide⟩) := by
  have hs : atomSpan ⟨5659,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5659,by decide⟩ = (⟨3387217,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5659,by decide⟩ = (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5659_0_0j0
  · exact n5659_0_0j1
  · exact n5659_0_0j2
  · exact n5659_0_0j3
  · exact n5659_0_0j4
  · exact n5659_0_0j5
  · exact n5659_0_0j6
  · exact n5659_0_0j7
  · exact n5659_0_0j8
  · exact n5659_0_0j9
  · exact n5659_0_0j10
private theorem n5660_0_0j0 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t0
private theorem n5660_0_0j1 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t1
private theorem n5660_0_0j2 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t2
private theorem n5660_0_0j3 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t3
private theorem n5660_0_0j5 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t5
private theorem n5660_0_0j6 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5660_0_0v (fun _ => activeSpan129) n5660_0_0t6
private theorem n5660_0_0j7 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t7
private theorem n5660_0_0j8 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t8
private theorem n5660_0_0j9 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5660_0_0v (by simp) n5660_0_0t9
private theorem n5660_0_0j4 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5660_valid endpointValue5661_valid endpointPass5660_4
private theorem n5660_0_0j10 : SpanFeatureComponent (atomOwner ⟨5660,by decide⟩) 129 (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5660_valid endpointValue5661_valid endpointPass5660_10
theorem atomReplay5660 : Numerics.SpanFeatureBounds (atomOwner ⟨5660,by decide⟩) (atomSpan ⟨5660,by decide⟩) (atomLeft ⟨5660,by decide⟩) (atomRight ⟨5660,by decide⟩) := by
  have hs : atomSpan ⟨5660,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5660,by decide⟩ = (⟨29265924707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5660,by decide⟩ = (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5660_0_0j0
  · exact n5660_0_0j1
  · exact n5660_0_0j2
  · exact n5660_0_0j3
  · exact n5660_0_0j4
  · exact n5660_0_0j5
  · exact n5660_0_0j6
  · exact n5660_0_0j7
  · exact n5660_0_0j8
  · exact n5660_0_0j9
  · exact n5660_0_0j10
private theorem n5661_0_0j0 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t0
private theorem n5661_0_0j1 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t1
private theorem n5661_0_0j2 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t2
private theorem n5661_0_0j3 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t3
private theorem n5661_0_0j5 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t5
private theorem n5661_0_0j6 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5661_0_0v (fun _ => activeSpan129) n5661_0_0t6
private theorem n5661_0_0j7 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t7
private theorem n5661_0_0j8 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t8
private theorem n5661_0_0j9 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5661_0_0v (by simp) n5661_0_0t9
private theorem n5661_0_0j4 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5661_valid endpointValue5662_valid endpointPass5661_4
private theorem n5661_0_0j10 : SpanFeatureComponent (atomOwner ⟨5661,by decide⟩) 129 (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) (⟨216790127,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5661_valid endpointValue5662_valid endpointPass5661_10
theorem atomReplay5661 : Numerics.SpanFeatureBounds (atomOwner ⟨5661,by decide⟩) (atomSpan ⟨5661,by decide⟩) (atomLeft ⟨5661,by decide⟩) (atomRight ⟨5661,by decide⟩) := by
  have hs : atomSpan ⟨5661,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5661,by decide⟩ = (⟨3658286933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5661,by decide⟩ = (⟨216790127,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5661_0_0j0
  · exact n5661_0_0j1
  · exact n5661_0_0j2
  · exact n5661_0_0j3
  · exact n5661_0_0j4
  · exact n5661_0_0j5
  · exact n5661_0_0j6
  · exact n5661_0_0j7
  · exact n5661_0_0j8
  · exact n5661_0_0j9
  · exact n5661_0_0j10
private theorem n5662_0_0j0 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t0
private theorem n5662_0_0j1 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t1
private theorem n5662_0_0j2 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t2
private theorem n5662_0_0j3 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t3
private theorem n5662_0_0j5 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t5
private theorem n5662_0_0j6 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5662_0_0v (fun _ => activeSpan129) n5662_0_0t6
private theorem n5662_0_0j7 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t7
private theorem n5662_0_0j8 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t8
private theorem n5662_0_0j9 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5662_0_0v (by simp) n5662_0_0t9
private theorem n5662_0_0j4 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5662_valid endpointValue5663_valid endpointPass5662_4
private theorem n5662_0_0j10 : SpanFeatureComponent (atomOwner ⟨5662,by decide⟩) 129 (⟨216790127,335544320,by decide,by decide⟩ : ℚ) (⟨57162187,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5662_valid endpointValue5663_valid endpointPass5662_10
theorem atomReplay5662 : Numerics.SpanFeatureBounds (atomOwner ⟨5662,by decide⟩) (atomSpan ⟨5662,by decide⟩) (atomLeft ⟨5662,by decide⟩) (atomRight ⟨5662,by decide⟩) := by
  have hs : atomSpan ⟨5662,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5662,by decide⟩ = (⟨216790127,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5662,by decide⟩ = (⟨57162187,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5662_0_0j0
  · exact n5662_0_0j1
  · exact n5662_0_0j2
  · exact n5662_0_0j3
  · exact n5662_0_0j4
  · exact n5662_0_0j5
  · exact n5662_0_0j6
  · exact n5662_0_0j7
  · exact n5662_0_0j8
  · exact n5662_0_0j9
  · exact n5662_0_0j10
private theorem n5663_0_0j0 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t0
private theorem n5663_0_0j1 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t1
private theorem n5663_0_0j2 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t2
private theorem n5663_0_0j3 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t3
private theorem n5663_0_0j5 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t5
private theorem n5663_0_0j6 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5663_0_0v (fun _ => activeSpan129) n5663_0_0t6
private theorem n5663_0_0j7 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t7
private theorem n5663_0_0j8 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t8
private theorem n5663_0_0j9 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5663_0_0v (by simp) n5663_0_0t9
private theorem n5663_0_0j4 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5663_valid endpointValue5664_valid endpointPass5663_4
private theorem n5663_0_0j10 : SpanFeatureComponent (atomOwner ⟨5663,by decide⟩) 129 (⟨57162187,88473600,by decide,by decide⟩ : ℚ) (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5663_valid endpointValue5664_valid endpointPass5663_10
theorem atomReplay5663 : Numerics.SpanFeatureBounds (atomOwner ⟨5663,by decide⟩) (atomSpan ⟨5663,by decide⟩) (atomLeft ⟨5663,by decide⟩) (atomRight ⟨5663,by decide⟩) := by
  have hs : atomSpan ⟨5663,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5663,by decide⟩ = (⟨57162187,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5663,by decide⟩ = (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5663_0_0j0
  · exact n5663_0_0j1
  · exact n5663_0_0j2
  · exact n5663_0_0j3
  · exact n5663_0_0j4
  · exact n5663_0_0j5
  · exact n5663_0_0j6
  · exact n5663_0_0j7
  · exact n5663_0_0j8
  · exact n5663_0_0j9
  · exact n5663_0_0j10

theorem replayPart176 : CoversIndices AtomReplayed 5632 5664 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5632 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5632
  · intro h
    exact atomReplay5633
  · intro h
    exact atomReplay5634
  · intro h
    exact atomReplay5635
  · intro h
    exact atomReplay5636
  · intro h
    exact atomReplay5637
  · intro h
    exact atomReplay5638
  · intro h
    exact atomReplay5639
  · intro h
    exact atomReplay5640
  · intro h
    exact atomReplay5641
  · intro h
    exact atomReplay5642
  · intro h
    exact atomReplay5643
  · intro h
    exact atomReplay5644
  · intro h
    exact atomReplay5645
  · intro h
    exact atomReplay5646
  · intro h
    exact atomReplay5647
  · intro h
    exact atomReplay5648
  · intro h
    exact atomReplay5649
  · intro h
    exact atomReplay5650
  · intro h
    exact atomReplay5651
  · intro h
    exact atomReplay5652
  · intro h
    exact atomReplay5653
  · intro h
    exact atomReplay5654
  · intro h
    exact atomReplay5655
  · intro h
    exact atomReplay5656
  · intro h
    exact atomReplay5657
  · intro h
    exact atomReplay5658
  · intro h
    exact atomReplay5659
  · intro h
    exact atomReplay5660
  · intro h
    exact atomReplay5661
  · intro h
    exact atomReplay5662
  · intro h
    exact atomReplay5663
end Frankl.CertificateFeature
