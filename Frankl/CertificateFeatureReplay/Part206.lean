import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part206
import Frankl.CertificateFeatureReplay.Part204
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6592_0_0j0 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t0
private theorem n6592_0_0j1 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t1
private theorem n6592_0_0j2 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t2
private theorem n6592_0_0j3 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t3
private theorem n6592_0_0j5 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t5
private theorem n6592_0_0j6 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6592_0_0v (fun _ => activeSpan130) n6592_0_0t6
private theorem n6592_0_0j7 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t7
private theorem n6592_0_0j8 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t8
private theorem n6592_0_0j9 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6592_0_0v (by simp) n6592_0_0t9
private theorem n6592_0_0j4 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6592_valid endpointValue6593_valid endpointPass6592_4
private theorem n6592_0_0j10 : SpanFeatureComponent (atomOwner ⟨6592,by decide⟩) 130 (⟨462756997,707788800,by decide,by decide⟩ : ℚ) (⟨219383933,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6592_valid endpointValue6593_valid endpointPass6592_10
theorem atomReplay6592 : Numerics.SpanFeatureBounds (atomOwner ⟨6592,by decide⟩) (atomSpan ⟨6592,by decide⟩) (atomLeft ⟨6592,by decide⟩) (atomRight ⟨6592,by decide⟩) := by
  have hs : atomSpan ⟨6592,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6592,by decide⟩ = (⟨462756997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6592,by decide⟩ = (⟨219383933,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6592_0_0j0
  · exact n6592_0_0j1
  · exact n6592_0_0j2
  · exact n6592_0_0j3
  · exact n6592_0_0j4
  · exact n6592_0_0j5
  · exact n6592_0_0j6
  · exact n6592_0_0j7
  · exact n6592_0_0j8
  · exact n6592_0_0j9
  · exact n6592_0_0j10
private theorem n6593_0_0j0 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t0
private theorem n6593_0_0j1 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t1
private theorem n6593_0_0j2 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t2
private theorem n6593_0_0j3 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t3
private theorem n6593_0_0j5 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t5
private theorem n6593_0_0j6 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6593_0_0v (fun _ => activeSpan130) n6593_0_0t6
private theorem n6593_0_0j7 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t7
private theorem n6593_0_0j8 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t8
private theorem n6593_0_0j9 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6593_0_0v (by simp) n6593_0_0t9
private theorem n6593_0_0j4 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6593_valid endpointValue6594_valid endpointPass6593_4
private theorem n6593_0_0j10 : SpanFeatureComponent (atomOwner ⟨6593,by decide⟩) 130 (⟨219383933,335544320,by decide,by decide⟩ : ℚ) (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6593_valid endpointValue6594_valid endpointPass6593_10
theorem atomReplay6593 : Numerics.SpanFeatureBounds (atomOwner ⟨6593,by decide⟩) (atomSpan ⟨6593,by decide⟩) (atomLeft ⟨6593,by decide⟩) (atomRight ⟨6593,by decide⟩) := by
  have hs : atomSpan ⟨6593,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6593,by decide⟩ = (⟨219383933,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6593,by decide⟩ = (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6593_0_0j0
  · exact n6593_0_0j1
  · exact n6593_0_0j2
  · exact n6593_0_0j3
  · exact n6593_0_0j4
  · exact n6593_0_0j5
  · exact n6593_0_0j6
  · exact n6593_0_0j7
  · exact n6593_0_0j8
  · exact n6593_0_0j9
  · exact n6593_0_0j10
private theorem n6594_0_0j0 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t0
private theorem n6594_0_0j1 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t1
private theorem n6594_0_0j2 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t2
private theorem n6594_0_0j3 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t3
private theorem n6594_0_0j5 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t5
private theorem n6594_0_0j6 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6594_0_0v (fun _ => activeSpan130) n6594_0_0t6
private theorem n6594_0_0j7 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t7
private theorem n6594_0_0j8 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t8
private theorem n6594_0_0j9 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6594_0_0v (by simp) n6594_0_0t9
private theorem n6594_0_0j4 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6594_valid endpointValue6595_valid endpointPass6594_4
private theorem n6594_0_0j10 : SpanFeatureComponent (atomOwner ⟨6594,by decide⟩) 130 (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6594_valid endpointValue6595_valid endpointPass6594_10
theorem atomReplay6594 : Numerics.SpanFeatureBounds (atomOwner ⟨6594,by decide⟩) (atomSpan ⟨6594,by decide⟩) (atomLeft ⟨6594,by decide⟩) (atomRight ⟨6594,by decide⟩) := by
  have hs : atomSpan ⟨6594,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6594,by decide⟩ = (⟨3702151657,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6594,by decide⟩ = (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6594_0_0j0
  · exact n6594_0_0j1
  · exact n6594_0_0j2
  · exact n6594_0_0j3
  · exact n6594_0_0j4
  · exact n6594_0_0j5
  · exact n6594_0_0j6
  · exact n6594_0_0j7
  · exact n6594_0_0j8
  · exact n6594_0_0j9
  · exact n6594_0_0j10
private theorem n6595_0_0j0 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t0
private theorem n6595_0_0j1 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t1
private theorem n6595_0_0j2 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t2
private theorem n6595_0_0j3 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t3
private theorem n6595_0_0j5 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t5
private theorem n6595_0_0j6 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6595_0_0v (fun _ => activeSpan130) n6595_0_0t6
private theorem n6595_0_0j7 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t7
private theorem n6595_0_0j8 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t8
private theorem n6595_0_0j9 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6595_0_0v (by simp) n6595_0_0t9
private theorem n6595_0_0j4 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6595_valid endpointValue6596_valid endpointPass6595_4
private theorem n6595_0_0j10 : SpanFeatureComponent (atomOwner ⟨6595,by decide⟩) 130 (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) (⟨267813,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6595_valid endpointValue6596_valid endpointPass6595_10
theorem atomReplay6595 : Numerics.SpanFeatureBounds (atomOwner ⟨6595,by decide⟩) (atomSpan ⟨6595,by decide⟩) (atomLeft ⟨6595,by decide⟩) (atomRight ⟨6595,by decide⟩) := by
  have hs : atomSpan ⟨6595,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6595,by decide⟩ = (⟨5923518941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6595,by decide⟩ = (⟨267813,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6595_0_0j0
  · exact n6595_0_0j1
  · exact n6595_0_0j2
  · exact n6595_0_0j3
  · exact n6595_0_0j4
  · exact n6595_0_0j5
  · exact n6595_0_0j6
  · exact n6595_0_0j7
  · exact n6595_0_0j8
  · exact n6595_0_0j9
  · exact n6595_0_0j10
private theorem n6596_0_0j0 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t0
private theorem n6596_0_0j1 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t1
private theorem n6596_0_0j2 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t2
private theorem n6596_0_0j3 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t3
private theorem n6596_0_0j5 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t5
private theorem n6596_0_0j6 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6596_0_0v (fun _ => activeSpan130) n6596_0_0t6
private theorem n6596_0_0j7 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t7
private theorem n6596_0_0j8 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t8
private theorem n6596_0_0j9 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6596_0_0v (by simp) n6596_0_0t9
private theorem n6596_0_0j4 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6596_valid endpointValue6597_valid endpointPass6596_4
private theorem n6596_0_0j10 : SpanFeatureComponent (atomOwner ⟨6596,by decide⟩) 130 (⟨267813,409600,by decide,by decide⟩ : ℚ) (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6596_valid endpointValue6597_valid endpointPass6596_10
theorem atomReplay6596 : Numerics.SpanFeatureBounds (atomOwner ⟨6596,by decide⟩) (atomSpan ⟨6596,by decide⟩) (atomLeft ⟨6596,by decide⟩) (atomRight ⟨6596,by decide⟩) := by
  have hs : atomSpan ⟨6596,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6596,by decide⟩ = (⟨267813,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6596,by decide⟩ = (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6596_0_0j0
  · exact n6596_0_0j1
  · exact n6596_0_0j2
  · exact n6596_0_0j3
  · exact n6596_0_0j4
  · exact n6596_0_0j5
  · exact n6596_0_0j6
  · exact n6596_0_0j7
  · exact n6596_0_0j8
  · exact n6596_0_0j9
  · exact n6596_0_0j10
private theorem n6597_0_0j0 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t0
private theorem n6597_0_0j1 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t1
private theorem n6597_0_0j2 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t2
private theorem n6597_0_0j3 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t3
private theorem n6597_0_0j5 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t5
private theorem n6597_0_0j6 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6597_0_0v (fun _ => activeSpan130) n6597_0_0t6
private theorem n6597_0_0j7 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t7
private theorem n6597_0_0j8 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t8
private theorem n6597_0_0j9 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6597_0_0v (by simp) n6597_0_0t9
private theorem n6597_0_0j4 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6597_valid endpointValue6598_valid endpointPass6597_4
private theorem n6597_0_0j10 : SpanFeatureComponent (atomOwner ⟨6597,by decide⟩) 130 (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6597_valid endpointValue6598_valid endpointPass6597_10
theorem atomReplay6597 : Numerics.SpanFeatureBounds (atomOwner ⟨6597,by decide⟩) (atomSpan ⟨6597,by decide⟩) (atomLeft ⟨6597,by decide⟩) (atomRight ⟨6597,by decide⟩) := by
  have hs : atomSpan ⟨6597,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6597,by decide⟩ = (⟨29618355023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6597,by decide⟩ = (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6597_0_0j0
  · exact n6597_0_0j1
  · exact n6597_0_0j2
  · exact n6597_0_0j3
  · exact n6597_0_0j4
  · exact n6597_0_0j5
  · exact n6597_0_0j6
  · exact n6597_0_0j7
  · exact n6597_0_0j8
  · exact n6597_0_0j9
  · exact n6597_0_0j10
private theorem n6598_0_0j0 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t0
private theorem n6598_0_0j1 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t1
private theorem n6598_0_0j2 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t2
private theorem n6598_0_0j3 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t3
private theorem n6598_0_0j5 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t5
private theorem n6598_0_0j6 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6598_0_0v (fun _ => activeSpan130) n6598_0_0t6
private theorem n6598_0_0j7 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t7
private theorem n6598_0_0j8 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t8
private theorem n6598_0_0j9 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6598_0_0v (by simp) n6598_0_0t9
private theorem n6598_0_0j4 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6598_valid endpointValue6599_valid endpointPass6598_4
private theorem n6598_0_0j10 : SpanFeatureComponent (atomOwner ⟨6598,by decide⟩) 130 (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6598_valid endpointValue6599_valid endpointPass6598_10
theorem atomReplay6598 : Numerics.SpanFeatureBounds (atomOwner ⟨6598,by decide⟩) (atomSpan ⟨6598,by decide⟩) (atomLeft ⟨6598,by decide⟩) (atomRight ⟨6598,by decide⟩) := by
  have hs : atomSpan ⟨6598,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6598,by decide⟩ = (⟨740468347,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6598,by decide⟩ = (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6598_0_0j0
  · exact n6598_0_0j1
  · exact n6598_0_0j2
  · exact n6598_0_0j3
  · exact n6598_0_0j4
  · exact n6598_0_0j5
  · exact n6598_0_0j6
  · exact n6598_0_0j7
  · exact n6598_0_0j8
  · exact n6598_0_0j9
  · exact n6598_0_0j10
private theorem n6599_0_0j0 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t0
private theorem n6599_0_0j1 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t1
private theorem n6599_0_0j2 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t2
private theorem n6599_0_0j3 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t3
private theorem n6599_0_0j5 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t5
private theorem n6599_0_0j6 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6599_0_0v (fun _ => activeSpan130) n6599_0_0t6
private theorem n6599_0_0j7 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t7
private theorem n6599_0_0j8 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t8
private theorem n6599_0_0j9 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6599_0_0v (by simp) n6599_0_0t9
private theorem n6599_0_0j4 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6599_valid endpointValue6600_valid endpointPass6599_4
private theorem n6599_0_0j10 : SpanFeatureComponent (atomOwner ⟨6599,by decide⟩) 130 (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) (⟨92560903,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6599_valid endpointValue6600_valid endpointPass6599_10
theorem atomReplay6599 : Numerics.SpanFeatureBounds (atomOwner ⟨6599,by decide⟩) (atomSpan ⟨6599,by decide⟩) (atomLeft ⟨6599,by decide⟩) (atomRight ⟨6599,by decide⟩) := by
  have hs : atomSpan ⟨6599,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6599,by decide⟩ = (⟨1097004143,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6599,by decide⟩ = (⟨92560903,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6599_0_0j0
  · exact n6599_0_0j1
  · exact n6599_0_0j2
  · exact n6599_0_0j3
  · exact n6599_0_0j4
  · exact n6599_0_0j5
  · exact n6599_0_0j6
  · exact n6599_0_0j7
  · exact n6599_0_0j8
  · exact n6599_0_0j9
  · exact n6599_0_0j10
private theorem n6600_0_0j0 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t0
private theorem n6600_0_0j1 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t1
private theorem n6600_0_0j2 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t2
private theorem n6600_0_0j3 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t3
private theorem n6600_0_0j5 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t5
private theorem n6600_0_0j6 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6600_0_0v (fun _ => activeSpan130) n6600_0_0t6
private theorem n6600_0_0j7 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t7
private theorem n6600_0_0j8 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t8
private theorem n6600_0_0j9 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6600_0_0v (by simp) n6600_0_0t9
private theorem n6600_0_0j4 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6600_valid endpointValue6601_valid endpointPass6600_4
private theorem n6600_0_0j10 : SpanFeatureComponent (atomOwner ⟨6600,by decide⟩) 130 (⟨92560903,141557760,by decide,by decide⟩ : ℚ) (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6600_valid endpointValue6601_valid endpointPass6600_10
theorem atomReplay6600 : Numerics.SpanFeatureBounds (atomOwner ⟨6600,by decide⟩) (atomSpan ⟨6600,by decide⟩) (atomLeft ⟨6600,by decide⟩) (atomRight ⟨6600,by decide⟩) := by
  have hs : atomSpan ⟨6600,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6600,by decide⟩ = (⟨92560903,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6600,by decide⟩ = (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6600_0_0j0
  · exact n6600_0_0j1
  · exact n6600_0_0j2
  · exact n6600_0_0j3
  · exact n6600_0_0j4
  · exact n6600_0_0j5
  · exact n6600_0_0j6
  · exact n6600_0_0j7
  · exact n6600_0_0j8
  · exact n6600_0_0j9
  · exact n6600_0_0j10
private theorem n6601_0_0j0 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t0
private theorem n6601_0_0j1 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t1
private theorem n6601_0_0j2 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t2
private theorem n6601_0_0j3 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t3
private theorem n6601_0_0j5 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t5
private theorem n6601_0_0j6 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6601_0_0v (fun _ => activeSpan130) n6601_0_0t6
private theorem n6601_0_0j7 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t7
private theorem n6601_0_0j8 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t8
private theorem n6601_0_0j9 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6601_0_0v (by simp) n6601_0_0t9
private theorem n6601_0_0j4 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6601_valid endpointValue6602_valid endpointPass6601_4
private theorem n6601_0_0j10 : SpanFeatureComponent (atomOwner ⟨6601,by decide⟩) 130 (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) (⟨137130743,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6601_valid endpointValue6602_valid endpointPass6601_10
theorem atomReplay6601 : Numerics.SpanFeatureBounds (atomOwner ⟨6601,by decide⟩) (atomSpan ⟨6601,by decide⟩) (atomLeft ⟨6601,by decide⟩) (atomRight ⟨6601,by decide⟩) := by
  have hs : atomSpan ⟨6601,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6601,by decide⟩ = (⟨29619865171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6601,by decide⟩ = (⟨137130743,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6601_0_0j0
  · exact n6601_0_0j1
  · exact n6601_0_0j2
  · exact n6601_0_0j3
  · exact n6601_0_0j4
  · exact n6601_0_0j5
  · exact n6601_0_0j6
  · exact n6601_0_0j7
  · exact n6601_0_0j8
  · exact n6601_0_0j9
  · exact n6601_0_0j10
private theorem n6602_0_0j0 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t0
private theorem n6602_0_0j1 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t1
private theorem n6602_0_0j2 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t2
private theorem n6602_0_0j3 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t3
private theorem n6602_0_0j5 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t5
private theorem n6602_0_0j6 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6602_0_0v (fun _ => activeSpan130) n6602_0_0t6
private theorem n6602_0_0j7 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t7
private theorem n6602_0_0j8 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t8
private theorem n6602_0_0j9 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6602_0_0v (by simp) n6602_0_0t9
private theorem n6602_0_0j4 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6602_valid endpointValue6603_valid endpointPass6602_4
private theorem n6602_0_0j10 : SpanFeatureComponent (atomOwner ⟨6602,by decide⟩) 130 (⟨137130743,209715200,by decide,by decide⟩ : ℚ) (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6602_valid endpointValue6603_valid endpointPass6602_10
theorem atomReplay6602 : Numerics.SpanFeatureBounds (atomOwner ⟨6602,by decide⟩) (atomSpan ⟨6602,by decide⟩) (atomLeft ⟨6602,by decide⟩) (atomRight ⟨6602,by decide⟩) := by
  have hs : atomSpan ⟨6602,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6602,by decide⟩ = (⟨137130743,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6602,by decide⟩ = (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6602_0_0j0
  · exact n6602_0_0j1
  · exact n6602_0_0j2
  · exact n6602_0_0j3
  · exact n6602_0_0j4
  · exact n6602_0_0j5
  · exact n6602_0_0j6
  · exact n6602_0_0j7
  · exact n6602_0_0j8
  · exact n6602_0_0j9
  · exact n6602_0_0j10
private theorem n6603_0_0j0 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t0
private theorem n6603_0_0j1 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t1
private theorem n6603_0_0j2 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t2
private theorem n6603_0_0j3 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t3
private theorem n6603_0_0j5 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t5
private theorem n6603_0_0j6 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6603_0_0v (fun _ => activeSpan130) n6603_0_0t6
private theorem n6603_0_0j7 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t7
private theorem n6603_0_0j8 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t8
private theorem n6603_0_0j9 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6603_0_0v (by simp) n6603_0_0t9
private theorem n6603_0_0j4 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6603_valid endpointValue6604_valid endpointPass6603_4
private theorem n6603_0_0j10 : SpanFeatureComponent (atomOwner ⟨6603,by decide⟩) 130 (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) (⟨57853493,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6603_valid endpointValue6604_valid endpointPass6603_10
theorem atomReplay6603 : Numerics.SpanFeatureBounds (atomOwner ⟨6603,by decide⟩) (atomSpan ⟨6603,by decide⟩) (atomLeft ⟨6603,by decide⟩) (atomRight ⟨6603,by decide⟩) := by
  have hs : atomSpan ⟨6603,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6603,by decide⟩ = (⟨5924122981,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6603,by decide⟩ = (⟨57853493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6603_0_0j0
  · exact n6603_0_0j1
  · exact n6603_0_0j2
  · exact n6603_0_0j3
  · exact n6603_0_0j4
  · exact n6603_0_0j5
  · exact n6603_0_0j6
  · exact n6603_0_0j7
  · exact n6603_0_0j8
  · exact n6603_0_0j9
  · exact n6603_0_0j10
private theorem n6604_0_0j0 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t0
private theorem n6604_0_0j1 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t1
private theorem n6604_0_0j2 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t2
private theorem n6604_0_0j3 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t3
private theorem n6604_0_0j5 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t5
private theorem n6604_0_0j6 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6604_0_0v (fun _ => activeSpan130) n6604_0_0t6
private theorem n6604_0_0j7 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t7
private theorem n6604_0_0j8 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t8
private theorem n6604_0_0j9 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6604_0_0v (by simp) n6604_0_0t9
private theorem n6604_0_0j4 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6604_valid endpointValue6605_valid endpointPass6604_4
private theorem n6604_0_0j10 : SpanFeatureComponent (atomOwner ⟨6604,by decide⟩) 130 (⟨57853493,88473600,by decide,by decide⟩ : ℚ) (⟨219417489,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6604_valid endpointValue6605_valid endpointPass6604_10
theorem atomReplay6604 : Numerics.SpanFeatureBounds (atomOwner ⟨6604,by decide⟩) (atomSpan ⟨6604,by decide⟩) (atomLeft ⟨6604,by decide⟩) (atomRight ⟨6604,by decide⟩) := by
  have hs : atomSpan ⟨6604,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6604,by decide⟩ = (⟨57853493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6604,by decide⟩ = (⟨219417489,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6604_0_0j0
  · exact n6604_0_0j1
  · exact n6604_0_0j2
  · exact n6604_0_0j3
  · exact n6604_0_0j4
  · exact n6604_0_0j5
  · exact n6604_0_0j6
  · exact n6604_0_0j7
  · exact n6604_0_0j8
  · exact n6604_0_0j9
  · exact n6604_0_0j10
private theorem n6605_0_0j0 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t0
private theorem n6605_0_0j1 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t1
private theorem n6605_0_0j2 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t2
private theorem n6605_0_0j3 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t3
private theorem n6605_0_0j5 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t5
private theorem n6605_0_0j6 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6605_0_0v (fun _ => activeSpan130) n6605_0_0t6
private theorem n6605_0_0j7 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t7
private theorem n6605_0_0j8 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t8
private theorem n6605_0_0j9 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6605_0_0v (by simp) n6605_0_0t9
private theorem n6605_0_0j4 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6605_valid endpointValue6606_valid endpointPass6605_4
private theorem n6605_0_0j10 : SpanFeatureComponent (atomOwner ⟨6605,by decide⟩) 130 (⟨219417489,335544320,by decide,by decide⟩ : ℚ) (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6605_valid endpointValue6606_valid endpointPass6605_10
theorem atomReplay6605 : Numerics.SpanFeatureBounds (atomOwner ⟨6605,by decide⟩) (atomSpan ⟨6605,by decide⟩) (atomLeft ⟨6605,by decide⟩) (atomRight ⟨6605,by decide⟩) := by
  have hs : atomSpan ⟨6605,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6605,by decide⟩ = (⟨219417489,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6605,by decide⟩ = (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6605_0_0j0
  · exact n6605_0_0j1
  · exact n6605_0_0j2
  · exact n6605_0_0j3
  · exact n6605_0_0j4
  · exact n6605_0_0j5
  · exact n6605_0_0j6
  · exact n6605_0_0j7
  · exact n6605_0_0j8
  · exact n6605_0_0j9
  · exact n6605_0_0j10
private theorem n6606_0_0j0 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t0
private theorem n6606_0_0j1 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t1
private theorem n6606_0_0j2 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t2
private theorem n6606_0_0j3 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t3
private theorem n6606_0_0j5 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t5
private theorem n6606_0_0j6 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6606_0_0v (fun _ => activeSpan130) n6606_0_0t6
private theorem n6606_0_0j7 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t7
private theorem n6606_0_0j8 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t8
private theorem n6606_0_0j9 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6606_0_0v (by simp) n6606_0_0t9
private theorem n6606_0_0j4 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6606_valid endpointValue6607_valid endpointPass6606_4
private theorem n6606_0_0j10 : SpanFeatureComponent (atomOwner ⟨6606,by decide⟩) 130 (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6606_valid endpointValue6607_valid endpointPass6606_10
theorem atomReplay6606 : Numerics.SpanFeatureBounds (atomOwner ⟨6606,by decide⟩) (atomSpan ⟨6606,by decide⟩) (atomLeft ⟨6606,by decide⟩) (atomRight ⟨6606,by decide⟩) := by
  have hs : atomSpan ⟨6606,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6606,by decide⟩ = (⟨3702716587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6606,by decide⟩ = (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6606_0_0j0
  · exact n6606_0_0j1
  · exact n6606_0_0j2
  · exact n6606_0_0j3
  · exact n6606_0_0j4
  · exact n6606_0_0j5
  · exact n6606_0_0j6
  · exact n6606_0_0j7
  · exact n6606_0_0j8
  · exact n6606_0_0j9
  · exact n6606_0_0j10
private theorem n6607_0_0j0 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t0
private theorem n6607_0_0j1 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t1
private theorem n6607_0_0j2 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t2
private theorem n6607_0_0j3 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t3
private theorem n6607_0_0j5 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t5
private theorem n6607_0_0j6 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6607_0_0v (fun _ => activeSpan130) n6607_0_0t6
private theorem n6607_0_0j7 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t7
private theorem n6607_0_0j8 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t8
private theorem n6607_0_0j9 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6607_0_0v (by simp) n6607_0_0t9
private theorem n6607_0_0j4 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6607_valid endpointValue6608_valid endpointPass6607_4
private theorem n6607_0_0j10 : SpanFeatureComponent (atomOwner ⟨6607,by decide⟩) 130 (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) (⟨3428527,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6607_valid endpointValue6608_valid endpointPass6607_10
theorem atomReplay6607 : Numerics.SpanFeatureBounds (atomOwner ⟨6607,by decide⟩) (atomSpan ⟨6607,by decide⟩) (atomLeft ⟨6607,by decide⟩) (atomRight ⟨6607,by decide⟩) := by
  have hs : atomSpan ⟨6607,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6607,by decide⟩ = (⟨29622103453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6607,by decide⟩ = (⟨3428527,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6607_0_0j0
  · exact n6607_0_0j1
  · exact n6607_0_0j2
  · exact n6607_0_0j3
  · exact n6607_0_0j4
  · exact n6607_0_0j5
  · exact n6607_0_0j6
  · exact n6607_0_0j7
  · exact n6607_0_0j8
  · exact n6607_0_0j9
  · exact n6607_0_0j10
private theorem n6608_0_0j0 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t0
private theorem n6608_0_0j1 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t1
private theorem n6608_0_0j2 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t2
private theorem n6608_0_0j3 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t3
private theorem n6608_0_0j5 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t5
private theorem n6608_0_0j6 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6608_0_0v (fun _ => activeSpan130) n6608_0_0t6
private theorem n6608_0_0j7 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t7
private theorem n6608_0_0j8 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t8
private theorem n6608_0_0j9 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6608_0_0v (by simp) n6608_0_0t9
private theorem n6608_0_0j4 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6608_valid endpointValue6609_valid endpointPass6608_4
private theorem n6608_0_0j10 : SpanFeatureComponent (atomOwner ⟨6608,by decide⟩) 130 (⟨3428527,5242880,by decide,by decide⟩ : ℚ) (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6608_valid endpointValue6609_valid endpointPass6608_10
theorem atomReplay6608 : Numerics.SpanFeatureBounds (atomOwner ⟨6608,by decide⟩) (atomSpan ⟨6608,by decide⟩) (atomLeft ⟨6608,by decide⟩) (atomRight ⟨6608,by decide⟩) := by
  have hs : atomSpan ⟨6608,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6608,by decide⟩ = (⟨3428527,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6608,by decide⟩ = (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6608_0_0j0
  · exact n6608_0_0j1
  · exact n6608_0_0j2
  · exact n6608_0_0j3
  · exact n6608_0_0j4
  · exact n6608_0_0j5
  · exact n6608_0_0j6
  · exact n6608_0_0j7
  · exact n6608_0_0j8
  · exact n6608_0_0j9
  · exact n6608_0_0j10
private theorem n6609_0_0j0 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t0
private theorem n6609_0_0j1 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t1
private theorem n6609_0_0j2 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t2
private theorem n6609_0_0j3 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t3
private theorem n6609_0_0j5 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t5
private theorem n6609_0_0j6 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6609_0_0v (fun _ => activeSpan130) n6609_0_0t6
private theorem n6609_0_0j7 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t7
private theorem n6609_0_0j8 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t8
private theorem n6609_0_0j9 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6609_0_0v (by simp) n6609_0_0t9
private theorem n6609_0_0j4 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6609_valid endpointValue6610_valid endpointPass6609_4
private theorem n6609_0_0j10 : SpanFeatureComponent (atomOwner ⟨6609,by decide⟩) 130 (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6609_valid endpointValue6610_valid endpointPass6609_10
theorem atomReplay6609 : Numerics.SpanFeatureBounds (atomOwner ⟨6609,by decide⟩) (atomSpan ⟨6609,by decide⟩) (atomLeft ⟨6609,by decide⟩) (atomRight ⟨6609,by decide⟩) := by
  have hs : atomSpan ⟨6609,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6609,by decide⟩ = (⟨29622842171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6609,by decide⟩ = (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6609_0_0j0
  · exact n6609_0_0j1
  · exact n6609_0_0j2
  · exact n6609_0_0j3
  · exact n6609_0_0j4
  · exact n6609_0_0j5
  · exact n6609_0_0j6
  · exact n6609_0_0j7
  · exact n6609_0_0j8
  · exact n6609_0_0j9
  · exact n6609_0_0j10
private theorem n6610_0_0j0 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t0
private theorem n6610_0_0j1 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t1
private theorem n6610_0_0j2 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t2
private theorem n6610_0_0j3 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t3
private theorem n6610_0_0j5 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t5
private theorem n6610_0_0j6 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6610_0_0v (fun _ => activeSpan130) n6610_0_0t6
private theorem n6610_0_0j7 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t7
private theorem n6610_0_0j8 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t8
private theorem n6610_0_0j9 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6610_0_0v (by simp) n6610_0_0t9
private theorem n6610_0_0j4 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6610_valid endpointValue6611_valid endpointPass6610_4
private theorem n6610_0_0j10 : SpanFeatureComponent (atomOwner ⟨6610,by decide⟩) 130 (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6610_valid endpointValue6611_valid endpointPass6610_10
theorem atomReplay6610 : Numerics.SpanFeatureBounds (atomOwner ⟨6610,by decide⟩) (atomSpan ⟨6610,by decide⟩) (atomLeft ⟨6610,by decide⟩) (atomRight ⟨6610,by decide⟩) := by
  have hs : atomSpan ⟨6610,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6610,by decide⟩ = (⟨740580253,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6610,by decide⟩ = (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6610_0_0j0
  · exact n6610_0_0j1
  · exact n6610_0_0j2
  · exact n6610_0_0j3
  · exact n6610_0_0j4
  · exact n6610_0_0j5
  · exact n6610_0_0j6
  · exact n6610_0_0j7
  · exact n6610_0_0j8
  · exact n6610_0_0j9
  · exact n6610_0_0j10
private theorem n6611_0_0j0 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t0
private theorem n6611_0_0j1 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t1
private theorem n6611_0_0j2 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t2
private theorem n6611_0_0j3 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t3
private theorem n6611_0_0j5 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t5
private theorem n6611_0_0j6 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6611_0_0v (fun _ => activeSpan130) n6611_0_0t6
private theorem n6611_0_0j7 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t7
private theorem n6611_0_0j8 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t8
private theorem n6611_0_0j9 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6611_0_0v (by simp) n6611_0_0t9
private theorem n6611_0_0j4 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6611_valid endpointValue6612_valid endpointPass6611_4
private theorem n6611_0_0j10 : SpanFeatureComponent (atomOwner ⟨6611,by decide⟩) 130 (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) (⟨904051,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6611_valid endpointValue6612_valid endpointPass6611_10
theorem atomReplay6611 : Numerics.SpanFeatureBounds (atomOwner ⟨6611,by decide⟩) (atomSpan ⟨6611,by decide⟩) (atomLeft ⟨6611,by decide⟩) (atomRight ⟨6611,by decide⟩) := by
  have hs : atomSpan ⟨6611,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6611,by decide⟩ = (⟨1097169523,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6611,by decide⟩ = (⟨904051,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6611_0_0j0
  · exact n6611_0_0j1
  · exact n6611_0_0j2
  · exact n6611_0_0j3
  · exact n6611_0_0j4
  · exact n6611_0_0j5
  · exact n6611_0_0j6
  · exact n6611_0_0j7
  · exact n6611_0_0j8
  · exact n6611_0_0j9
  · exact n6611_0_0j10
private theorem n6612_0_0j0 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t0
private theorem n6612_0_0j1 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t1
private theorem n6612_0_0j2 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t2
private theorem n6612_0_0j3 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t3
private theorem n6612_0_0j5 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t5
private theorem n6612_0_0j6 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6612_0_0v (fun _ => activeSpan130) n6612_0_0t6
private theorem n6612_0_0j7 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t7
private theorem n6612_0_0j8 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t8
private theorem n6612_0_0j9 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6612_0_0v (by simp) n6612_0_0t9
private theorem n6612_0_0j4 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6612_valid endpointValue6613_valid endpointPass6612_4
private theorem n6612_0_0j10 : SpanFeatureComponent (atomOwner ⟨6612,by decide⟩) 130 (⟨904051,1382400,by decide,by decide⟩ : ℚ) (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6612_valid endpointValue6613_valid endpointPass6612_10
theorem atomReplay6612 : Numerics.SpanFeatureBounds (atomOwner ⟨6612,by decide⟩) (atomSpan ⟨6612,by decide⟩) (atomLeft ⟨6612,by decide⟩) (atomRight ⟨6612,by decide⟩) := by
  have hs : atomSpan ⟨6612,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6612,by decide⟩ = (⟨904051,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6612,by decide⟩ = (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6612_0_0j0
  · exact n6612_0_0j1
  · exact n6612_0_0j2
  · exact n6612_0_0j3
  · exact n6612_0_0j4
  · exact n6612_0_0j5
  · exact n6612_0_0j6
  · exact n6612_0_0j7
  · exact n6612_0_0j8
  · exact n6612_0_0j9
  · exact n6612_0_0j10
private theorem n6613_0_0j0 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t0
private theorem n6613_0_0j1 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t1
private theorem n6613_0_0j2 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t2
private theorem n6613_0_0j3 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t3
private theorem n6613_0_0j5 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t5
private theorem n6613_0_0j6 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6613_0_0v (fun _ => activeSpan130) n6613_0_0t6
private theorem n6613_0_0j7 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t7
private theorem n6613_0_0j8 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t8
private theorem n6613_0_0j9 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6613_0_0v (by simp) n6613_0_0t9
private theorem n6613_0_0j4 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6613_valid endpointValue6614_valid endpointPass6613_4
private theorem n6613_0_0j10 : SpanFeatureComponent (atomOwner ⟨6613,by decide⟩) 130 (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) (⟨137151261,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6613_valid endpointValue6614_valid endpointPass6613_10
theorem atomReplay6613 : Numerics.SpanFeatureBounds (atomOwner ⟨6613,by decide⟩) (atomSpan ⟨6613,by decide⟩) (atomLeft ⟨6613,by decide⟩) (atomRight ⟨6613,by decide⟩) := by
  have hs : atomSpan ⟨6613,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6613,by decide⟩ = (⟨5924861651,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6613,by decide⟩ = (⟨137151261,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6613_0_0j0
  · exact n6613_0_0j1
  · exact n6613_0_0j2
  · exact n6613_0_0j3
  · exact n6613_0_0j4
  · exact n6613_0_0j5
  · exact n6613_0_0j6
  · exact n6613_0_0j7
  · exact n6613_0_0j8
  · exact n6613_0_0j9
  · exact n6613_0_0j10
private theorem n6614_0_0j0 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t0
private theorem n6614_0_0j1 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t1
private theorem n6614_0_0j2 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t2
private theorem n6614_0_0j3 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t3
private theorem n6614_0_0j5 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t5
private theorem n6614_0_0j6 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6614_0_0v (fun _ => activeSpan130) n6614_0_0t6
private theorem n6614_0_0j7 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t7
private theorem n6614_0_0j8 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t8
private theorem n6614_0_0j9 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6614_0_0v (by simp) n6614_0_0t9
private theorem n6614_0_0j4 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6614_valid endpointValue6615_valid endpointPass6614_4
private theorem n6614_0_0j10 : SpanFeatureComponent (atomOwner ⟨6614,by decide⟩) 130 (⟨137151261,209715200,by decide,by decide⟩ : ℚ) (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6614_valid endpointValue6615_valid endpointPass6614_10
theorem atomReplay6614 : Numerics.SpanFeatureBounds (atomOwner ⟨6614,by decide⟩) (atomSpan ⟨6614,by decide⟩) (atomLeft ⟨6614,by decide⟩) (atomRight ⟨6614,by decide⟩) := by
  have hs : atomSpan ⟨6614,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6614,by decide⟩ = (⟨137151261,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6614,by decide⟩ = (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6614_0_0j0
  · exact n6614_0_0j1
  · exact n6614_0_0j2
  · exact n6614_0_0j3
  · exact n6614_0_0j4
  · exact n6614_0_0j5
  · exact n6614_0_0j6
  · exact n6614_0_0j7
  · exact n6614_0_0j8
  · exact n6614_0_0j9
  · exact n6614_0_0j10
private theorem n6615_0_0j0 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t0
private theorem n6615_0_0j1 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t1
private theorem n6615_0_0j2 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t2
private theorem n6615_0_0j3 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t3
private theorem n6615_0_0j5 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t5
private theorem n6615_0_0j6 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6615_0_0v (fun _ => activeSpan130) n6615_0_0t6
private theorem n6615_0_0j7 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t7
private theorem n6615_0_0j8 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t8
private theorem n6615_0_0j9 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6615_0_0v (by simp) n6615_0_0t9
private theorem n6615_0_0j4 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6615_valid endpointValue6616_valid endpointPass6615_4
private theorem n6615_0_0j10 : SpanFeatureComponent (atomOwner ⟨6615,by decide⟩) 130 (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) (⟨462896839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6615_valid endpointValue6616_valid endpointPass6615_10
theorem atomReplay6615 : Numerics.SpanFeatureBounds (atomOwner ⟨6615,by decide⟩) (atomSpan ⟨6615,by decide⟩) (atomLeft ⟨6615,by decide⟩) (atomRight ⟨6615,by decide⟩) := by
  have hs : atomSpan ⟨6615,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6615,by decide⟩ = (⟨1185001421,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6615,by decide⟩ = (⟨462896839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6615_0_0j0
  · exact n6615_0_0j1
  · exact n6615_0_0j2
  · exact n6615_0_0j3
  · exact n6615_0_0j4
  · exact n6615_0_0j5
  · exact n6615_0_0j6
  · exact n6615_0_0j7
  · exact n6615_0_0j8
  · exact n6615_0_0j9
  · exact n6615_0_0j10
private theorem n6616_0_0j0 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t0
private theorem n6616_0_0j1 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t1
private theorem n6616_0_0j2 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t2
private theorem n6616_0_0j3 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t3
private theorem n6616_0_0j5 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t5
private theorem n6616_0_0j6 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6616_0_0v (fun _ => activeSpan130) n6616_0_0t6
private theorem n6616_0_0j7 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t7
private theorem n6616_0_0j8 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t8
private theorem n6616_0_0j9 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6616_0_0v (by simp) n6616_0_0t9
private theorem n6616_0_0j4 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6616_valid endpointValue6617_valid endpointPass6616_4
private theorem n6616_0_0j10 : SpanFeatureComponent (atomOwner ⟨6616,by decide⟩) 130 (⟨462896839,707788800,by decide,by decide⟩ : ℚ) (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6616_valid endpointValue6617_valid endpointPass6616_10
theorem atomReplay6616 : Numerics.SpanFeatureBounds (atomOwner ⟨6616,by decide⟩) (atomSpan ⟨6616,by decide⟩) (atomLeft ⟨6616,by decide⟩) (atomRight ⟨6616,by decide⟩) := by
  have hs : atomSpan ⟨6616,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6616,by decide⟩ = (⟨462896839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6616,by decide⟩ = (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6616_0_0j0
  · exact n6616_0_0j1
  · exact n6616_0_0j2
  · exact n6616_0_0j3
  · exact n6616_0_0j4
  · exact n6616_0_0j5
  · exact n6616_0_0j6
  · exact n6616_0_0j7
  · exact n6616_0_0j8
  · exact n6616_0_0j9
  · exact n6616_0_0j10
private theorem n6617_0_0j0 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t0
private theorem n6617_0_0j1 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t1
private theorem n6617_0_0j2 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t2
private theorem n6617_0_0j3 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t3
private theorem n6617_0_0j5 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t5
private theorem n6617_0_0j6 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6617_0_0v (fun _ => activeSpan130) n6617_0_0t6
private theorem n6617_0_0j7 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t7
private theorem n6617_0_0j8 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t8
private theorem n6617_0_0j9 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6617_0_0v (by simp) n6617_0_0t9
private theorem n6617_0_0j4 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6617_valid endpointValue6618_valid endpointPass6617_4
private theorem n6617_0_0j10 : SpanFeatureComponent (atomOwner ⟨6617,by decide⟩) 130 (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6617_valid endpointValue6618_valid endpointPass6617_10
theorem atomReplay6617 : Numerics.SpanFeatureBounds (atomOwner ⟨6617,by decide⟩) (atomSpan ⟨6617,by decide⟩) (atomLeft ⟨6617,by decide⟩) (atomRight ⟨6617,by decide⟩) := by
  have hs : atomSpan ⟨6617,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6617,by decide⟩ = (⟨1097250329,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6617,by decide⟩ = (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6617_0_0j0
  · exact n6617_0_0j1
  · exact n6617_0_0j2
  · exact n6617_0_0j3
  · exact n6617_0_0j4
  · exact n6617_0_0j5
  · exact n6617_0_0j6
  · exact n6617_0_0j7
  · exact n6617_0_0j8
  · exact n6617_0_0j9
  · exact n6617_0_0j10
private theorem n6618_0_0j0 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t0
private theorem n6618_0_0j1 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t1
private theorem n6618_0_0j2 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t2
private theorem n6618_0_0j3 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t3
private theorem n6618_0_0j5 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t5
private theorem n6618_0_0j6 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6618_0_0v (fun _ => activeSpan130) n6618_0_0t6
private theorem n6618_0_0j7 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t7
private theorem n6618_0_0j8 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t8
private theorem n6618_0_0j9 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6618_0_0v (by simp) n6618_0_0t9
private theorem n6618_0_0j4 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6618_valid endpointValue6619_valid endpointPass6618_4
private theorem n6618_0_0j10 : SpanFeatureComponent (atomOwner ⟨6618,by decide⟩) 130 (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6618_valid endpointValue6619_valid endpointPass6618_10
theorem atomReplay6618 : Numerics.SpanFeatureBounds (atomOwner ⟨6618,by decide⟩) (atomSpan ⟨6618,by decide⟩) (atomLeft ⟨6618,by decide⟩) (atomRight ⟨6618,by decide⟩) := by
  have hs : atomSpan ⟨6618,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6618,by decide⟩ = (⟨740652977,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6618,by decide⟩ = (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6618_0_0j0
  · exact n6618_0_0j1
  · exact n6618_0_0j2
  · exact n6618_0_0j3
  · exact n6618_0_0j4
  · exact n6618_0_0j5
  · exact n6618_0_0j6
  · exact n6618_0_0j7
  · exact n6618_0_0j8
  · exact n6618_0_0j9
  · exact n6618_0_0j10
private theorem n6619_0_0j0 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t0
private theorem n6619_0_0j1 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t1
private theorem n6619_0_0j2 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t2
private theorem n6619_0_0j3 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t3
private theorem n6619_0_0j5 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t5
private theorem n6619_0_0j6 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6619_0_0v (fun _ => activeSpan130) n6619_0_0t6
private theorem n6619_0_0j7 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t7
private theorem n6619_0_0j8 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t8
private theorem n6619_0_0j9 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6619_0_0v (by simp) n6619_0_0t9
private theorem n6619_0_0j4 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6619_valid endpointValue6620_valid endpointPass6619_4
private theorem n6619_0_0j10 : SpanFeatureComponent (atomOwner ⟨6619,by decide⟩) 130 (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) (⟨428629,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6619_valid endpointValue6620_valid endpointPass6619_10
theorem atomReplay6619 : Numerics.SpanFeatureBounds (atomOwner ⟨6619,by decide⟩) (atomSpan ⟨6619,by decide⟩) (atomLeft ⟨6619,by decide⟩) (atomRight ⟨6619,by decide⟩) := by
  have hs : atomSpan ⟨6619,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6619,by decide⟩ = (⟨29626478281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6619,by decide⟩ = (⟨428629,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6619_0_0j0
  · exact n6619_0_0j1
  · exact n6619_0_0j2
  · exact n6619_0_0j3
  · exact n6619_0_0j4
  · exact n6619_0_0j5
  · exact n6619_0_0j6
  · exact n6619_0_0j7
  · exact n6619_0_0j8
  · exact n6619_0_0j9
  · exact n6619_0_0j10
private theorem n6620_0_0j0 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t0
private theorem n6620_0_0j1 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t1
private theorem n6620_0_0j2 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t2
private theorem n6620_0_0j3 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t3
private theorem n6620_0_0j5 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t5
private theorem n6620_0_0j6 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6620_0_0v (fun _ => activeSpan130) n6620_0_0t6
private theorem n6620_0_0j7 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t7
private theorem n6620_0_0j8 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t8
private theorem n6620_0_0j9 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6620_0_0v (by simp) n6620_0_0t9
private theorem n6620_0_0j4 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6620_valid endpointValue6621_valid endpointPass6620_4
private theorem n6620_0_0j10 : SpanFeatureComponent (atomOwner ⟨6620,by decide⟩) 130 (⟨428629,655360,by decide,by decide⟩ : ℚ) (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6620_valid endpointValue6621_valid endpointPass6620_10
theorem atomReplay6620 : Numerics.SpanFeatureBounds (atomOwner ⟨6620,by decide⟩) (atomSpan ⟨6620,by decide⟩) (atomLeft ⟨6620,by decide⟩) (atomRight ⟨6620,by decide⟩) := by
  have hs : atomSpan ⟨6620,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6620,by decide⟩ = (⟨428629,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6620,by decide⟩ = (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6620_0_0j0
  · exact n6620_0_0j1
  · exact n6620_0_0j2
  · exact n6620_0_0j3
  · exact n6620_0_0j4
  · exact n6620_0_0j5
  · exact n6620_0_0j6
  · exact n6620_0_0j7
  · exact n6620_0_0j8
  · exact n6620_0_0j9
  · exact n6620_0_0j10
private theorem n6621_0_0j0 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t0
private theorem n6621_0_0j1 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t1
private theorem n6621_0_0j2 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t2
private theorem n6621_0_0j3 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t3
private theorem n6621_0_0j5 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t5
private theorem n6621_0_0j6 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6621_0_0v (fun _ => activeSpan130) n6621_0_0t6
private theorem n6621_0_0j7 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t7
private theorem n6621_0_0j8 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t8
private theorem n6621_0_0j9 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6621_0_0v (by simp) n6621_0_0t9
private theorem n6621_0_0j4 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6621_valid endpointValue6622_valid endpointPass6621_4
private theorem n6621_0_0j10 : SpanFeatureComponent (atomOwner ⟨6621,by decide⟩) 130 (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6621_valid endpointValue6622_valid endpointPass6621_10
theorem atomReplay6621 : Numerics.SpanFeatureBounds (atomOwner ⟨6621,by decide⟩) (atomSpan ⟨6621,by decide⟩) (atomLeft ⟨6621,by decide⟩) (atomRight ⟨6621,by decide⟩) := by
  have hs : atomSpan ⟨6621,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6621,by decide⟩ = (⟨29627193671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6621,by decide⟩ = (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6621_0_0j0
  · exact n6621_0_0j1
  · exact n6621_0_0j2
  · exact n6621_0_0j3
  · exact n6621_0_0j4
  · exact n6621_0_0j5
  · exact n6621_0_0j6
  · exact n6621_0_0j7
  · exact n6621_0_0j8
  · exact n6621_0_0j9
  · exact n6621_0_0j10
private theorem n6622_0_0j0 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t0
private theorem n6622_0_0j1 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t1
private theorem n6622_0_0j2 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t2
private theorem n6622_0_0j3 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t3
private theorem n6622_0_0j5 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t5
private theorem n6622_0_0j6 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6622_0_0v (fun _ => activeSpan130) n6622_0_0t6
private theorem n6622_0_0j7 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t7
private theorem n6622_0_0j8 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t8
private theorem n6622_0_0j9 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6622_0_0v (by simp) n6622_0_0t9
private theorem n6622_0_0j4 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6622_valid endpointValue6623_valid endpointPass6622_4
private theorem n6622_0_0j10 : SpanFeatureComponent (atomOwner ⟨6622,by decide⟩) 130 (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) (⟨219465963,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6622_valid endpointValue6623_valid endpointPass6622_10
theorem atomReplay6622 : Numerics.SpanFeatureBounds (atomOwner ⟨6622,by decide⟩) (atomSpan ⟨6622,by decide⟩) (atomLeft ⟨6622,by decide⟩) (atomRight ⟨6622,by decide⟩) := by
  have hs : atomSpan ⟨6622,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6622,by decide⟩ = (⟨3703443731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6622,by decide⟩ = (⟨219465963,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6622_0_0j0
  · exact n6622_0_0j1
  · exact n6622_0_0j2
  · exact n6622_0_0j3
  · exact n6622_0_0j4
  · exact n6622_0_0j5
  · exact n6622_0_0j6
  · exact n6622_0_0j7
  · exact n6622_0_0j8
  · exact n6622_0_0j9
  · exact n6622_0_0j10
private theorem n6623_0_0j0 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t0
private theorem n6623_0_0j1 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t1
private theorem n6623_0_0j2 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t2
private theorem n6623_0_0j3 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t3
private theorem n6623_0_0j5 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t5
private theorem n6623_0_0j6 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6623_0_0v (fun _ => activeSpan130) n6623_0_0t6
private theorem n6623_0_0j7 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t7
private theorem n6623_0_0j8 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t8
private theorem n6623_0_0j9 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6623_0_0v (by simp) n6623_0_0t9
private theorem n6623_0_0j4 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6623_valid endpointValue6624_valid endpointPass6623_4
private theorem n6623_0_0j10 : SpanFeatureComponent (atomOwner ⟨6623,by decide⟩) 130 (⟨219465963,335544320,by decide,by decide⟩ : ℚ) (⟨462941549,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6623_valid endpointValue6624_valid endpointPass6623_10
theorem atomReplay6623 : Numerics.SpanFeatureBounds (atomOwner ⟨6623,by decide⟩) (atomSpan ⟨6623,by decide⟩) (atomLeft ⟨6623,by decide⟩) (atomRight ⟨6623,by decide⟩) := by
  have hs : atomSpan ⟨6623,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6623,by decide⟩ = (⟨219465963,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6623,by decide⟩ = (⟨462941549,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6623_0_0j0
  · exact n6623_0_0j1
  · exact n6623_0_0j2
  · exact n6623_0_0j3
  · exact n6623_0_0j4
  · exact n6623_0_0j5
  · exact n6623_0_0j6
  · exact n6623_0_0j7
  · exact n6623_0_0j8
  · exact n6623_0_0j9
  · exact n6623_0_0j10

theorem replayPart206 : CoversIndices AtomReplayed 6592 6624 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6592 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6592
  · intro h
    exact atomReplay6593
  · intro h
    exact atomReplay6594
  · intro h
    exact atomReplay6595
  · intro h
    exact atomReplay6596
  · intro h
    exact atomReplay6597
  · intro h
    exact atomReplay6598
  · intro h
    exact atomReplay6599
  · intro h
    exact atomReplay6600
  · intro h
    exact atomReplay6601
  · intro h
    exact atomReplay6602
  · intro h
    exact atomReplay6603
  · intro h
    exact atomReplay6604
  · intro h
    exact atomReplay6605
  · intro h
    exact atomReplay6606
  · intro h
    exact atomReplay6607
  · intro h
    exact atomReplay6608
  · intro h
    exact atomReplay6609
  · intro h
    exact atomReplay6610
  · intro h
    exact atomReplay6611
  · intro h
    exact atomReplay6612
  · intro h
    exact atomReplay6613
  · intro h
    exact atomReplay6614
  · intro h
    exact atomReplay6615
  · intro h
    exact atomReplay6616
  · intro h
    exact atomReplay6617
  · intro h
    exact atomReplay6618
  · intro h
    exact atomReplay6619
  · intro h
    exact atomReplay6620
  · intro h
    exact atomReplay6621
  · intro h
    exact atomReplay6622
  · intro h
    exact atomReplay6623
end Frankl.CertificateFeature
