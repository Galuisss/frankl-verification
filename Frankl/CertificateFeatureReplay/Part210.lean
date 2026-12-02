import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part210
import Frankl.CertificateFeatureReplay.Part208
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6720_0_0j0 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t0
private theorem n6720_0_0j1 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t1
private theorem n6720_0_0j2 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t2
private theorem n6720_0_0j3 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t3
private theorem n6720_0_0j5 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t5
private theorem n6720_0_0j6 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6720_0_0v (fun _ => activeSpan130) n6720_0_0t6
private theorem n6720_0_0j7 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t7
private theorem n6720_0_0j8 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t8
private theorem n6720_0_0j9 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6720_0_0v (by simp) n6720_0_0t9
private theorem n6720_0_0j4 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6720_valid endpointValue6721_valid endpointPass6720_4
private theorem n6720_0_0j10 : SpanFeatureComponent (atomOwner ⟨6720,by decide⟩) 130 (⟨92676769,141557760,by decide,by decide⟩ : ℚ) (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6720_valid endpointValue6721_valid endpointPass6720_10
theorem atomReplay6720 : Numerics.SpanFeatureBounds (atomOwner ⟨6720,by decide⟩) (atomSpan ⟨6720,by decide⟩) (atomLeft ⟨6720,by decide⟩) (atomRight ⟨6720,by decide⟩) := by
  have hs : atomSpan ⟨6720,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6720,by decide⟩ = (⟨92676769,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6720,by decide⟩ = (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6720_0_0j0
  · exact n6720_0_0j1
  · exact n6720_0_0j2
  · exact n6720_0_0j3
  · exact n6720_0_0j4
  · exact n6720_0_0j5
  · exact n6720_0_0j6
  · exact n6720_0_0j7
  · exact n6720_0_0j8
  · exact n6720_0_0j9
  · exact n6720_0_0j10
private theorem n6721_0_0j0 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t0
private theorem n6721_0_0j1 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t1
private theorem n6721_0_0j2 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t2
private theorem n6721_0_0j3 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t3
private theorem n6721_0_0j5 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t5
private theorem n6721_0_0j6 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6721_0_0v (fun _ => activeSpan130) n6721_0_0t6
private theorem n6721_0_0j7 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t7
private theorem n6721_0_0j8 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t8
private theorem n6721_0_0j9 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6721_0_0v (by simp) n6721_0_0t9
private theorem n6721_0_0j4 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6721_valid endpointValue6722_valid endpointPass6721_4
private theorem n6721_0_0j10 : SpanFeatureComponent (atomOwner ⟨6721,by decide⟩) 130 (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) (⟨137301003,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6721_valid endpointValue6722_valid endpointPass6721_10
theorem atomReplay6721 : Numerics.SpanFeatureBounds (atomOwner ⟨6721,by decide⟩) (atomSpan ⟨6721,by decide⟩) (atomLeft ⟨6721,by decide⟩) (atomRight ⟨6721,by decide⟩) := by
  have hs : atomSpan ⟨6721,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6721,by decide⟩ = (⟨29656792171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6721,by decide⟩ = (⟨137301003,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6721_0_0j0
  · exact n6721_0_0j1
  · exact n6721_0_0j2
  · exact n6721_0_0j3
  · exact n6721_0_0j4
  · exact n6721_0_0j5
  · exact n6721_0_0j6
  · exact n6721_0_0j7
  · exact n6721_0_0j8
  · exact n6721_0_0j9
  · exact n6721_0_0j10
private theorem n6722_0_0j0 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t0
private theorem n6722_0_0j1 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t1
private theorem n6722_0_0j2 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t2
private theorem n6722_0_0j3 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t3
private theorem n6722_0_0j5 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t5
private theorem n6722_0_0j6 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6722_0_0v (fun _ => activeSpan130) n6722_0_0t6
private theorem n6722_0_0j7 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t7
private theorem n6722_0_0j8 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t8
private theorem n6722_0_0j9 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6722_0_0v (by simp) n6722_0_0t9
private theorem n6722_0_0j4 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6722_valid endpointValue6723_valid endpointPass6722_4
private theorem n6722_0_0j10 : SpanFeatureComponent (atomOwner ⟨6722,by decide⟩) 130 (⟨137301003,209715200,by decide,by decide⟩ : ℚ) (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6722_valid endpointValue6723_valid endpointPass6722_10
theorem atomReplay6722 : Numerics.SpanFeatureBounds (atomOwner ⟨6722,by decide⟩) (atomSpan ⟨6722,by decide⟩) (atomLeft ⟨6722,by decide⟩) (atomRight ⟨6722,by decide⟩) := by
  have hs : atomSpan ⟨6722,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6722,by decide⟩ = (⟨137301003,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6722,by decide⟩ = (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6722_0_0j0
  · exact n6722_0_0j1
  · exact n6722_0_0j2
  · exact n6722_0_0j3
  · exact n6722_0_0j4
  · exact n6722_0_0j5
  · exact n6722_0_0j6
  · exact n6722_0_0j7
  · exact n6722_0_0j8
  · exact n6722_0_0j9
  · exact n6722_0_0j10
private theorem n6723_0_0j0 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t0
private theorem n6723_0_0j1 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t1
private theorem n6723_0_0j2 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t2
private theorem n6723_0_0j3 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t3
private theorem n6723_0_0j5 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t5
private theorem n6723_0_0j6 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6723_0_0v (fun _ => activeSpan130) n6723_0_0t6
private theorem n6723_0_0j7 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t7
private theorem n6723_0_0j8 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t8
private theorem n6723_0_0j9 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6723_0_0v (by simp) n6723_0_0t9
private theorem n6723_0_0j4 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6723_valid endpointValue6724_valid endpointPass6723_4
private theorem n6723_0_0j10 : SpanFeatureComponent (atomOwner ⟨6723,by decide⟩) 130 (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) (⟨7240591,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6723_valid endpointValue6724_valid endpointPass6723_10
theorem atomReplay6723 : Numerics.SpanFeatureBounds (atomOwner ⟨6723,by decide⟩) (atomSpan ⟨6723,by decide⟩) (atomLeft ⟨6723,by decide⟩) (atomRight ⟨6723,by decide⟩) := by
  have hs : atomSpan ⟨6723,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6723,by decide⟩ = (⟨5931447901,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6723,by decide⟩ = (⟨7240591,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6723_0_0j0
  · exact n6723_0_0j1
  · exact n6723_0_0j2
  · exact n6723_0_0j3
  · exact n6723_0_0j4
  · exact n6723_0_0j5
  · exact n6723_0_0j6
  · exact n6723_0_0j7
  · exact n6723_0_0j8
  · exact n6723_0_0j9
  · exact n6723_0_0j10
private theorem n6724_0_0j0 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t0
private theorem n6724_0_0j1 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t1
private theorem n6724_0_0j2 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t2
private theorem n6724_0_0j3 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t3
private theorem n6724_0_0j5 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t5
private theorem n6724_0_0j6 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6724_0_0v (fun _ => activeSpan130) n6724_0_0t6
private theorem n6724_0_0j7 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t7
private theorem n6724_0_0j8 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t8
private theorem n6724_0_0j9 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6724_0_0v (by simp) n6724_0_0t9
private theorem n6724_0_0j4 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6724_valid endpointValue6725_valid endpointPass6724_4
private theorem n6724_0_0j10 : SpanFeatureComponent (atomOwner ⟨6724,by decide⟩) 130 (⟨7240591,11059200,by decide,by decide⟩ : ℚ) (⟨219686521,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6724_valid endpointValue6725_valid endpointPass6724_10
theorem atomReplay6724 : Numerics.SpanFeatureBounds (atomOwner ⟨6724,by decide⟩) (atomSpan ⟨6724,by decide⟩) (atomLeft ⟨6724,by decide⟩) (atomRight ⟨6724,by decide⟩) := by
  have hs : atomSpan ⟨6724,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6724,by decide⟩ = (⟨7240591,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6724,by decide⟩ = (⟨219686521,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6724_0_0j0
  · exact n6724_0_0j1
  · exact n6724_0_0j2
  · exact n6724_0_0j3
  · exact n6724_0_0j4
  · exact n6724_0_0j5
  · exact n6724_0_0j6
  · exact n6724_0_0j7
  · exact n6724_0_0j8
  · exact n6724_0_0j9
  · exact n6724_0_0j10
private theorem n6725_0_0j0 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t0
private theorem n6725_0_0j1 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t1
private theorem n6725_0_0j2 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t2
private theorem n6725_0_0j3 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t3
private theorem n6725_0_0j5 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t5
private theorem n6725_0_0j6 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6725_0_0v (fun _ => activeSpan130) n6725_0_0t6
private theorem n6725_0_0j7 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t7
private theorem n6725_0_0j8 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t8
private theorem n6725_0_0j9 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6725_0_0v (by simp) n6725_0_0t9
private theorem n6725_0_0j4 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6725_valid endpointValue6726_valid endpointPass6725_4
private theorem n6725_0_0j10 : SpanFeatureComponent (atomOwner ⟨6725,by decide⟩) 130 (⟨219686521,335544320,by decide,by decide⟩ : ℚ) (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6725_valid endpointValue6726_valid endpointPass6725_10
theorem atomReplay6725 : Numerics.SpanFeatureBounds (atomOwner ⟨6725,by decide⟩) (atomSpan ⟨6725,by decide⟩) (atomLeft ⟨6725,by decide⟩) (atomRight ⟨6725,by decide⟩) := by
  have hs : atomSpan ⟨6725,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6725,by decide⟩ = (⟨219686521,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6725,by decide⟩ = (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6725_0_0j0
  · exact n6725_0_0j1
  · exact n6725_0_0j2
  · exact n6725_0_0j3
  · exact n6725_0_0j4
  · exact n6725_0_0j5
  · exact n6725_0_0j6
  · exact n6725_0_0j7
  · exact n6725_0_0j8
  · exact n6725_0_0j9
  · exact n6725_0_0j10
private theorem n6726_0_0j0 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t0
private theorem n6726_0_0j1 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t1
private theorem n6726_0_0j2 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t2
private theorem n6726_0_0j3 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t3
private theorem n6726_0_0j5 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t5
private theorem n6726_0_0j6 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6726_0_0v (fun _ => activeSpan130) n6726_0_0t6
private theorem n6726_0_0j7 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t7
private theorem n6726_0_0j8 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t8
private theorem n6726_0_0j9 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6726_0_0v (by simp) n6726_0_0t9
private theorem n6726_0_0j4 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6726_valid endpointValue6727_valid endpointPass6726_4
private theorem n6726_0_0j10 : SpanFeatureComponent (atomOwner ⟨6726,by decide⟩) 130 (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6726_valid endpointValue6727_valid endpointPass6726_10
theorem atomReplay6726 : Numerics.SpanFeatureBounds (atomOwner ⟨6726,by decide⟩) (atomSpan ⟨6726,by decide⟩) (atomLeft ⟨6726,by decide⟩) (atomRight ⟨6726,by decide⟩) := by
  have hs : atomSpan ⟨6726,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6726,by decide⟩ = (⟨3707237287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6726,by decide⟩ = (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6726_0_0j0
  · exact n6726_0_0j1
  · exact n6726_0_0j2
  · exact n6726_0_0j3
  · exact n6726_0_0j4
  · exact n6726_0_0j5
  · exact n6726_0_0j6
  · exact n6726_0_0j7
  · exact n6726_0_0j8
  · exact n6726_0_0j9
  · exact n6726_0_0j10
private theorem n6727_0_0j0 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t0
private theorem n6727_0_0j1 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t1
private theorem n6727_0_0j2 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t2
private theorem n6727_0_0j3 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t3
private theorem n6727_0_0j5 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t5
private theorem n6727_0_0j6 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6727_0_0v (fun _ => activeSpan130) n6727_0_0t6
private theorem n6727_0_0j7 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t7
private theorem n6727_0_0j8 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t8
private theorem n6727_0_0j9 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6727_0_0v (by simp) n6727_0_0t9
private theorem n6727_0_0j4 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6727_valid endpointValue6728_valid endpointPass6727_4
private theorem n6727_0_0j10 : SpanFeatureComponent (atomOwner ⟨6727,by decide⟩) 130 (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) (⟨3432677,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6727_valid endpointValue6728_valid endpointPass6727_10
theorem atomReplay6727 : Numerics.SpanFeatureBounds (atomOwner ⟨6727,by decide⟩) (atomSpan ⟨6727,by decide⟩) (atomLeft ⟨6727,by decide⟩) (atomRight ⟨6727,by decide⟩) := by
  have hs : atomSpan ⟨6727,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6727,by decide⟩ = (⟨29658114613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6727,by decide⟩ = (⟨3432677,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6727_0_0j0
  · exact n6727_0_0j1
  · exact n6727_0_0j2
  · exact n6727_0_0j3
  · exact n6727_0_0j4
  · exact n6727_0_0j5
  · exact n6727_0_0j6
  · exact n6727_0_0j7
  · exact n6727_0_0j8
  · exact n6727_0_0j9
  · exact n6727_0_0j10
private theorem n6728_0_0j0 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t0
private theorem n6728_0_0j1 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t1
private theorem n6728_0_0j2 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t2
private theorem n6728_0_0j3 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t3
private theorem n6728_0_0j5 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t5
private theorem n6728_0_0j6 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6728_0_0v (fun _ => activeSpan130) n6728_0_0t6
private theorem n6728_0_0j7 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t7
private theorem n6728_0_0j8 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t8
private theorem n6728_0_0j9 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6728_0_0v (by simp) n6728_0_0t9
private theorem n6728_0_0j4 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6728_valid endpointValue6729_valid endpointPass6728_4
private theorem n6728_0_0j10 : SpanFeatureComponent (atomOwner ⟨6728,by decide⟩) 130 (⟨3432677,5242880,by decide,by decide⟩ : ℚ) (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6728_valid endpointValue6729_valid endpointPass6728_10
theorem atomReplay6728 : Numerics.SpanFeatureBounds (atomOwner ⟨6728,by decide⟩) (atomSpan ⟨6728,by decide⟩) (atomLeft ⟨6728,by decide⟩) (atomRight ⟨6728,by decide⟩) := by
  have hs : atomSpan ⟨6728,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6728,by decide⟩ = (⟨3432677,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6728,by decide⟩ = (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6728_0_0j0
  · exact n6728_0_0j1
  · exact n6728_0_0j2
  · exact n6728_0_0j3
  · exact n6728_0_0j4
  · exact n6728_0_0j5
  · exact n6728_0_0j6
  · exact n6728_0_0j7
  · exact n6728_0_0j8
  · exact n6728_0_0j9
  · exact n6728_0_0j10
private theorem n6729_0_0j0 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t0
private theorem n6729_0_0j1 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t1
private theorem n6729_0_0j2 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t2
private theorem n6729_0_0j3 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t3
private theorem n6729_0_0j5 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t5
private theorem n6729_0_0j6 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6729_0_0v (fun _ => activeSpan130) n6729_0_0t6
private theorem n6729_0_0j7 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t7
private theorem n6729_0_0j8 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t8
private theorem n6729_0_0j9 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6729_0_0v (by simp) n6729_0_0t9
private theorem n6729_0_0j4 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6729_valid endpointValue6730_valid endpointPass6729_4
private theorem n6729_0_0j10 : SpanFeatureComponent (atomOwner ⟨6729,by decide⟩) 130 (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6729_valid endpointValue6730_valid endpointPass6729_10
theorem atomReplay6729 : Numerics.SpanFeatureBounds (atomOwner ⟨6729,by decide⟩) (atomSpan ⟨6729,by decide⟩) (atomLeft ⟨6729,by decide⟩) (atomRight ⟨6729,by decide⟩) := by
  have hs : atomSpan ⟨6729,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6729,by decide⟩ = (⟨29658542291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6729,by decide⟩ = (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6729_0_0j0
  · exact n6729_0_0j1
  · exact n6729_0_0j2
  · exact n6729_0_0j3
  · exact n6729_0_0j4
  · exact n6729_0_0j5
  · exact n6729_0_0j6
  · exact n6729_0_0j7
  · exact n6729_0_0j8
  · exact n6729_0_0j9
  · exact n6729_0_0j10
private theorem n6730_0_0j0 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t0
private theorem n6730_0_0j1 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t1
private theorem n6730_0_0j2 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t2
private theorem n6730_0_0j3 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t3
private theorem n6730_0_0j5 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t5
private theorem n6730_0_0j6 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6730_0_0v (fun _ => activeSpan130) n6730_0_0t6
private theorem n6730_0_0j7 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t7
private theorem n6730_0_0j8 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t8
private theorem n6730_0_0j9 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6730_0_0v (by simp) n6730_0_0t9
private theorem n6730_0_0j4 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6730_valid endpointValue6731_valid endpointPass6730_4
private theorem n6730_0_0j10 : SpanFeatureComponent (atomOwner ⟨6730,by decide⟩) 130 (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6730_valid endpointValue6731_valid endpointPass6730_10
theorem atomReplay6730 : Numerics.SpanFeatureBounds (atomOwner ⟨6730,by decide⟩) (atomSpan ⟨6730,by decide⟩) (atomLeft ⟨6730,by decide⟩) (atomRight ⟨6730,by decide⟩) := by
  have hs : atomSpan ⟨6730,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6730,by decide⟩ = (⟨741468841,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6730,by decide⟩ = (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6730_0_0j0
  · exact n6730_0_0j1
  · exact n6730_0_0j2
  · exact n6730_0_0j3
  · exact n6730_0_0j4
  · exact n6730_0_0j5
  · exact n6730_0_0j6
  · exact n6730_0_0j7
  · exact n6730_0_0j8
  · exact n6730_0_0j9
  · exact n6730_0_0j10
private theorem n6731_0_0j0 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t0
private theorem n6731_0_0j1 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t1
private theorem n6731_0_0j2 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t2
private theorem n6731_0_0j3 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t3
private theorem n6731_0_0j5 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t5
private theorem n6731_0_0j6 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6731_0_0v (fun _ => activeSpan130) n6731_0_0t6
private theorem n6731_0_0j7 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t7
private theorem n6731_0_0j8 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t8
private theorem n6731_0_0j9 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6731_0_0v (by simp) n6731_0_0t9
private theorem n6731_0_0j4 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6731_valid endpointValue6732_valid endpointPass6731_4
private theorem n6731_0_0j10 : SpanFeatureComponent (atomOwner ⟨6731,by decide⟩) 130 (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) (⟨57928069,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6731_valid endpointValue6732_valid endpointPass6731_10
theorem atomReplay6731 : Numerics.SpanFeatureBounds (atomOwner ⟨6731,by decide⟩) (atomSpan ⟨6731,by decide⟩) (atomLeft ⟨6731,by decide⟩) (atomRight ⟨6731,by decide⟩) := by
  have hs : atomSpan ⟨6731,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6731,by decide⟩ = (⟨1098480123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6731,by decide⟩ = (⟨57928069,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6731_0_0j0
  · exact n6731_0_0j1
  · exact n6731_0_0j2
  · exact n6731_0_0j3
  · exact n6731_0_0j4
  · exact n6731_0_0j5
  · exact n6731_0_0j6
  · exact n6731_0_0j7
  · exact n6731_0_0j8
  · exact n6731_0_0j9
  · exact n6731_0_0j10
private theorem n6732_0_0j0 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t0
private theorem n6732_0_0j1 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t1
private theorem n6732_0_0j2 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t2
private theorem n6732_0_0j3 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t3
private theorem n6732_0_0j5 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t5
private theorem n6732_0_0j6 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6732_0_0v (fun _ => activeSpan130) n6732_0_0t6
private theorem n6732_0_0j7 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t7
private theorem n6732_0_0j8 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t8
private theorem n6732_0_0j9 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6732_0_0v (by simp) n6732_0_0t9
private theorem n6732_0_0j4 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6732_valid endpointValue6733_valid endpointPass6732_4
private theorem n6732_0_0j10 : SpanFeatureComponent (atomOwner ⟨6732,by decide⟩) 130 (⟨57928069,88473600,by decide,by decide⟩ : ℚ) (⟨137312881,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6732_valid endpointValue6733_valid endpointPass6732_10
theorem atomReplay6732 : Numerics.SpanFeatureBounds (atomOwner ⟨6732,by decide⟩) (atomSpan ⟨6732,by decide⟩) (atomLeft ⟨6732,by decide⟩) (atomRight ⟨6732,by decide⟩) := by
  have hs : atomSpan ⟨6732,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6732,by decide⟩ = (⟨57928069,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6732,by decide⟩ = (⟨137312881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6732_0_0j0
  · exact n6732_0_0j1
  · exact n6732_0_0j2
  · exact n6732_0_0j3
  · exact n6732_0_0j4
  · exact n6732_0_0j5
  · exact n6732_0_0j6
  · exact n6732_0_0j7
  · exact n6732_0_0j8
  · exact n6732_0_0j9
  · exact n6732_0_0j10
private theorem n6733_0_0j0 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t0
private theorem n6733_0_0j1 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t1
private theorem n6733_0_0j2 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t2
private theorem n6733_0_0j3 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t3
private theorem n6733_0_0j5 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t5
private theorem n6733_0_0j6 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6733_0_0v (fun _ => activeSpan130) n6733_0_0t6
private theorem n6733_0_0j7 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t7
private theorem n6733_0_0j8 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t8
private theorem n6733_0_0j9 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6733_0_0v (by simp) n6733_0_0t9
private theorem n6733_0_0j4 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6733_valid endpointValue6734_valid endpointPass6733_4
private theorem n6733_0_0j10 : SpanFeatureComponent (atomOwner ⟨6733,by decide⟩) 130 (⟨137312881,209715200,by decide,by decide⟩ : ℚ) (⟨463437289,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6733_valid endpointValue6734_valid endpointPass6733_10
theorem atomReplay6733 : Numerics.SpanFeatureBounds (atomOwner ⟨6733,by decide⟩) (atomSpan ⟨6733,by decide⟩) (atomLeft ⟨6733,by decide⟩) (atomRight ⟨6733,by decide⟩) := by
  have hs : atomSpan ⟨6733,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6733,by decide⟩ = (⟨137312881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6733,by decide⟩ = (⟨463437289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6733_0_0j0
  · exact n6733_0_0j1
  · exact n6733_0_0j2
  · exact n6733_0_0j3
  · exact n6733_0_0j4
  · exact n6733_0_0j5
  · exact n6733_0_0j6
  · exact n6733_0_0j7
  · exact n6733_0_0j8
  · exact n6733_0_0j9
  · exact n6733_0_0j10
private theorem n6734_0_0j0 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t0
private theorem n6734_0_0j1 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t1
private theorem n6734_0_0j2 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t2
private theorem n6734_0_0j3 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t3
private theorem n6734_0_0j5 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t5
private theorem n6734_0_0j6 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6734_0_0v (fun _ => activeSpan130) n6734_0_0t6
private theorem n6734_0_0j7 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t7
private theorem n6734_0_0j8 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t8
private theorem n6734_0_0j9 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6734_0_0v (by simp) n6734_0_0t9
private theorem n6734_0_0j4 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6734_valid endpointValue6735_valid endpointPass6734_4
private theorem n6734_0_0j10 : SpanFeatureComponent (atomOwner ⟨6734,by decide⟩) 130 (⟨463437289,707788800,by decide,by decide⟩ : ℚ) (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6734_valid endpointValue6735_valid endpointPass6734_10
theorem atomReplay6734 : Numerics.SpanFeatureBounds (atomOwner ⟨6734,by decide⟩) (atomSpan ⟨6734,by decide⟩) (atomLeft ⟨6734,by decide⟩) (atomRight ⟨6734,by decide⟩) := by
  have hs : atomSpan ⟨6734,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6734,by decide⟩ = (⟨463437289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6734,by decide⟩ = (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6734_0_0j0
  · exact n6734_0_0j1
  · exact n6734_0_0j2
  · exact n6734_0_0j3
  · exact n6734_0_0j4
  · exact n6734_0_0j5
  · exact n6734_0_0j6
  · exact n6734_0_0j7
  · exact n6734_0_0j8
  · exact n6734_0_0j9
  · exact n6734_0_0j10
private theorem n6735_0_0j0 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t0
private theorem n6735_0_0j1 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t1
private theorem n6735_0_0j2 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t2
private theorem n6735_0_0j3 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t3
private theorem n6735_0_0j5 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t5
private theorem n6735_0_0j6 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6735_0_0v (fun _ => activeSpan130) n6735_0_0t6
private theorem n6735_0_0j7 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t7
private theorem n6735_0_0j8 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t8
private theorem n6735_0_0j9 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6735_0_0v (by simp) n6735_0_0t9
private theorem n6735_0_0j4 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6735_valid endpointValue6736_valid endpointPass6735_4
private theorem n6735_0_0j10 : SpanFeatureComponent (atomOwner ⟨6735,by decide⟩) 130 (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) (⟨1341,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6735_valid endpointValue6736_valid endpointPass6735_10
theorem atomReplay6735 : Numerics.SpanFeatureBounds (atomOwner ⟨6735,by decide⟩) (atomSpan ⟨6735,by decide⟩) (atomLeft ⟨6735,by decide⟩) (atomRight ⟨6735,by decide⟩) := by
  have hs : atomSpan ⟨6735,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6735,by decide⟩ = (⟨741509597,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6735,by decide⟩ = (⟨1341,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6735_0_0j0
  · exact n6735_0_0j1
  · exact n6735_0_0j2
  · exact n6735_0_0j3
  · exact n6735_0_0j4
  · exact n6735_0_0j5
  · exact n6735_0_0j6
  · exact n6735_0_0j7
  · exact n6735_0_0j8
  · exact n6735_0_0j9
  · exact n6735_0_0j10
private theorem n6736_0_0j0 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t0
private theorem n6736_0_0j1 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t1
private theorem n6736_0_0j2 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t2
private theorem n6736_0_0j3 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t3
private theorem n6736_0_0j5 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t5
private theorem n6736_0_0j6 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6736_0_0v (fun _ => activeSpan130) n6736_0_0t6
private theorem n6736_0_0j7 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t7
private theorem n6736_0_0j8 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t8
private theorem n6736_0_0j9 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6736_0_0v (by simp) n6736_0_0t9
private theorem n6736_0_0j4 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6736_valid endpointValue6737_valid endpointPass6736_4
private theorem n6736_0_0j10 : SpanFeatureComponent (atomOwner ⟨6736,by decide⟩) 130 (⟨1341,2048,by decide,by decide⟩ : ℚ) (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6736_valid endpointValue6737_valid endpointPass6736_10
theorem atomReplay6736 : Numerics.SpanFeatureBounds (atomOwner ⟨6736,by decide⟩) (atomSpan ⟨6736,by decide⟩) (atomLeft ⟨6736,by decide⟩) (atomRight ⟨6736,by decide⟩) := by
  have hs : atomSpan ⟨6736,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6736,by decide⟩ = (⟨1341,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6736,by decide⟩ = (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6736_0_0j0
  · exact n6736_0_0j1
  · exact n6736_0_0j2
  · exact n6736_0_0j3
  · exact n6736_0_0j4
  · exact n6736_0_0j5
  · exact n6736_0_0j6
  · exact n6736_0_0j7
  · exact n6736_0_0j8
  · exact n6736_0_0j9
  · exact n6736_0_0j10
private theorem n6737_0_0j0 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t0
private theorem n6737_0_0j1 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t1
private theorem n6737_0_0j2 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t2
private theorem n6737_0_0j3 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t3
private theorem n6737_0_0j5 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t5
private theorem n6737_0_0j6 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6737_0_0v (fun _ => activeSpan130) n6737_0_0t6
private theorem n6737_0_0j7 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t7
private theorem n6737_0_0j8 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t8
private theorem n6737_0_0j9 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6737_0_0v (by simp) n6737_0_0t9
private theorem n6737_0_0j4 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6737_valid endpointValue6738_valid endpointPass6737_4
private theorem n6737_0_0j10 : SpanFeatureComponent (atomOwner ⟨6737,by decide⟩) 130 (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) (⟨463461479,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6737_valid endpointValue6738_valid endpointPass6737_10
theorem atomReplay6737 : Numerics.SpanFeatureBounds (atomOwner ⟨6737,by decide⟩) (atomSpan ⟨6737,by decide⟩) (atomLeft ⟨6737,by decide⟩) (atomRight ⟨6737,by decide⟩) := by
  have hs : atomSpan ⟨6737,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6737,by decide⟩ = (⟨3707644751,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6737,by decide⟩ = (⟨463461479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6737_0_0j0
  · exact n6737_0_0j1
  · exact n6737_0_0j2
  · exact n6737_0_0j3
  · exact n6737_0_0j4
  · exact n6737_0_0j5
  · exact n6737_0_0j6
  · exact n6737_0_0j7
  · exact n6737_0_0j8
  · exact n6737_0_0j9
  · exact n6737_0_0j10
private theorem n6738_0_0j0 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t0
private theorem n6738_0_0j1 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t1
private theorem n6738_0_0j2 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t2
private theorem n6738_0_0j3 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t3
private theorem n6738_0_0j5 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t5
private theorem n6738_0_0j6 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6738_0_0v (fun _ => activeSpan130) n6738_0_0t6
private theorem n6738_0_0j7 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t7
private theorem n6738_0_0j8 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t8
private theorem n6738_0_0j9 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6738_0_0v (by simp) n6738_0_0t9
private theorem n6738_0_0j4 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6738_valid endpointValue6739_valid endpointPass6738_4
private theorem n6738_0_0j10 : SpanFeatureComponent (atomOwner ⟨6738,by decide⟩) 130 (⟨463461479,707788800,by decide,by decide⟩ : ℚ) (⟨137323631,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6738_valid endpointValue6739_valid endpointPass6738_10
theorem atomReplay6738 : Numerics.SpanFeatureBounds (atomOwner ⟨6738,by decide⟩) (atomSpan ⟨6738,by decide⟩) (atomLeft ⟨6738,by decide⟩) (atomRight ⟨6738,by decide⟩) := by
  have hs : atomSpan ⟨6738,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6738,by decide⟩ = (⟨463461479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6738,by decide⟩ = (⟨137323631,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6738_0_0j0
  · exact n6738_0_0j1
  · exact n6738_0_0j2
  · exact n6738_0_0j3
  · exact n6738_0_0j4
  · exact n6738_0_0j5
  · exact n6738_0_0j6
  · exact n6738_0_0j7
  · exact n6738_0_0j8
  · exact n6738_0_0j9
  · exact n6738_0_0j10
private theorem n6739_0_0j0 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t0
private theorem n6739_0_0j1 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t1
private theorem n6739_0_0j2 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t2
private theorem n6739_0_0j3 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t3
private theorem n6739_0_0j5 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t5
private theorem n6739_0_0j6 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6739_0_0v (fun _ => activeSpan130) n6739_0_0t6
private theorem n6739_0_0j7 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t7
private theorem n6739_0_0j8 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t8
private theorem n6739_0_0j9 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6739_0_0v (by simp) n6739_0_0t9
private theorem n6739_0_0j4 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6739_valid endpointValue6740_valid endpointPass6739_4
private theorem n6739_0_0j10 : SpanFeatureComponent (atomOwner ⟨6739,by decide⟩) 130 (⟨137323631,209715200,by decide,by decide⟩ : ℚ) (⟨11586823,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6739_valid endpointValue6740_valid endpointPass6739_10
theorem atomReplay6739 : Numerics.SpanFeatureBounds (atomOwner ⟨6739,by decide⟩) (atomSpan ⟨6739,by decide⟩) (atomLeft ⟨6739,by decide⟩) (atomRight ⟨6739,by decide⟩) := by
  have hs : atomSpan ⟨6739,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6739,by decide⟩ = (⟨137323631,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6739,by decide⟩ = (⟨11586823,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6739_0_0j0
  · exact n6739_0_0j1
  · exact n6739_0_0j2
  · exact n6739_0_0j3
  · exact n6739_0_0j4
  · exact n6739_0_0j5
  · exact n6739_0_0j6
  · exact n6739_0_0j7
  · exact n6739_0_0j8
  · exact n6739_0_0j9
  · exact n6739_0_0j10
private theorem n6740_0_0j0 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t0
private theorem n6740_0_0j1 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t1
private theorem n6740_0_0j2 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t2
private theorem n6740_0_0j3 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t3
private theorem n6740_0_0j5 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t5
private theorem n6740_0_0j6 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6740_0_0v (fun _ => activeSpan130) n6740_0_0t6
private theorem n6740_0_0j7 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t7
private theorem n6740_0_0j8 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t8
private theorem n6740_0_0j9 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6740_0_0v (by simp) n6740_0_0t9
private theorem n6740_0_0j4 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6740_valid endpointValue6741_valid endpointPass6740_4
private theorem n6740_0_0j10 : SpanFeatureComponent (atomOwner ⟨6740,by decide⟩) 130 (⟨11586823,17694720,by decide,by decide⟩ : ℚ) (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6740_valid endpointValue6741_valid endpointPass6740_10
theorem atomReplay6740 : Numerics.SpanFeatureBounds (atomOwner ⟨6740,by decide⟩) (atomSpan ⟨6740,by decide⟩) (atomLeft ⟨6740,by decide⟩) (atomRight ⟨6740,by decide⟩) := by
  have hs : atomSpan ⟨6740,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6740,by decide⟩ = (⟨11586823,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6740,by decide⟩ = (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6740_0_0j0
  · exact n6740_0_0j1
  · exact n6740_0_0j2
  · exact n6740_0_0j3
  · exact n6740_0_0j4
  · exact n6740_0_0j5
  · exact n6740_0_0j6
  · exact n6740_0_0j7
  · exact n6740_0_0j8
  · exact n6740_0_0j9
  · exact n6740_0_0j10
private theorem n6741_0_0j0 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t0
private theorem n6741_0_0j1 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t1
private theorem n6741_0_0j2 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t2
private theorem n6741_0_0j3 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t3
private theorem n6741_0_0j5 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t5
private theorem n6741_0_0j6 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6741_0_0v (fun _ => activeSpan130) n6741_0_0t6
private theorem n6741_0_0j7 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t7
private theorem n6741_0_0j8 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t8
private theorem n6741_0_0j9 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6741_0_0v (by simp) n6741_0_0t9
private theorem n6741_0_0j4 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6741_valid endpointValue6742_valid endpointPass6741_4
private theorem n6741_0_0j10 : SpanFeatureComponent (atomOwner ⟨6741,by decide⟩) 130 (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) (⟨17166071,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6741_valid endpointValue6742_valid endpointPass6741_10
theorem atomReplay6741 : Numerics.SpanFeatureBounds (atomOwner ⟨6741,by decide⟩) (atomSpan ⟨6741,by decide⟩) (atomLeft ⟨6741,by decide⟩) (atomRight ⟨6741,by decide⟩) := by
  have hs : atomSpan ⟨6741,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6741,by decide⟩ = (⟨741565559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6741,by decide⟩ = (⟨17166071,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6741_0_0j0
  · exact n6741_0_0j1
  · exact n6741_0_0j2
  · exact n6741_0_0j3
  · exact n6741_0_0j4
  · exact n6741_0_0j5
  · exact n6741_0_0j6
  · exact n6741_0_0j7
  · exact n6741_0_0j8
  · exact n6741_0_0j9
  · exact n6741_0_0j10
private theorem n6742_0_0j0 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t0
private theorem n6742_0_0j1 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t1
private theorem n6742_0_0j2 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t2
private theorem n6742_0_0j3 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t3
private theorem n6742_0_0j5 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t5
private theorem n6742_0_0j6 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6742_0_0v (fun _ => activeSpan130) n6742_0_0t6
private theorem n6742_0_0j7 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t7
private theorem n6742_0_0j8 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t8
private theorem n6742_0_0j9 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6742_0_0v (by simp) n6742_0_0t9
private theorem n6742_0_0j4 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6742_valid endpointValue6743_valid endpointPass6742_4
private theorem n6742_0_0j10 : SpanFeatureComponent (atomOwner ⟨6742,by decide⟩) 130 (⟨17166071,26214400,by decide,by decide⟩ : ℚ) (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6742_valid endpointValue6743_valid endpointPass6742_10
theorem atomReplay6742 : Numerics.SpanFeatureBounds (atomOwner ⟨6742,by decide⟩) (atomSpan ⟨6742,by decide⟩) (atomLeft ⟨6742,by decide⟩) (atomRight ⟨6742,by decide⟩) := by
  have hs : atomSpan ⟨6742,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6742,by decide⟩ = (⟨17166071,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6742,by decide⟩ = (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6742_0_0j0
  · exact n6742_0_0j1
  · exact n6742_0_0j2
  · exact n6742_0_0j3
  · exact n6742_0_0j4
  · exact n6742_0_0j5
  · exact n6742_0_0j6
  · exact n6742_0_0j7
  · exact n6742_0_0j8
  · exact n6742_0_0j9
  · exact n6742_0_0j10
private theorem n6743_0_0j0 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t0
private theorem n6743_0_0j1 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t1
private theorem n6743_0_0j2 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t2
private theorem n6743_0_0j3 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t3
private theorem n6743_0_0j5 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t5
private theorem n6743_0_0j6 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6743_0_0v (fun _ => activeSpan130) n6743_0_0t6
private theorem n6743_0_0j7 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t7
private theorem n6743_0_0j8 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t8
private theorem n6743_0_0j9 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6743_0_0v (by simp) n6743_0_0t9
private theorem n6743_0_0j4 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6743_valid endpointValue6744_valid endpointPass6743_4
private theorem n6743_0_0j10 : SpanFeatureComponent (atomOwner ⟨6743,by decide⟩) 130 (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) (⟨7242101,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6743_valid endpointValue6744_valid endpointPass6743_10
theorem atomReplay6743 : Numerics.SpanFeatureBounds (atomOwner ⟨6743,by decide⟩) (atomSpan ⟨6743,by decide⟩) (atomLeft ⟨6743,by decide⟩) (atomRight ⟨6743,by decide⟩) := by
  have hs : atomSpan ⟨6743,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6743,by decide⟩ = (⟨3707913977,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6743,by decide⟩ = (⟨7242101,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6743_0_0j0
  · exact n6743_0_0j1
  · exact n6743_0_0j2
  · exact n6743_0_0j3
  · exact n6743_0_0j4
  · exact n6743_0_0j5
  · exact n6743_0_0j6
  · exact n6743_0_0j7
  · exact n6743_0_0j8
  · exact n6743_0_0j9
  · exact n6743_0_0j10
private theorem n6744_0_0j0 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t0
private theorem n6744_0_0j1 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t1
private theorem n6744_0_0j2 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t2
private theorem n6744_0_0j3 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t3
private theorem n6744_0_0j5 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t5
private theorem n6744_0_0j6 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6744_0_0v (fun _ => activeSpan130) n6744_0_0t6
private theorem n6744_0_0j7 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t7
private theorem n6744_0_0j8 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t8
private theorem n6744_0_0j9 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6744_0_0v (by simp) n6744_0_0t9
private theorem n6744_0_0j4 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6744_valid endpointValue6745_valid endpointPass6744_4
private theorem n6744_0_0j10 : SpanFeatureComponent (atomOwner ⟨6744,by decide⟩) 130 (⟨7242101,11059200,by decide,by decide⟩ : ℚ) (⟨27466641,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6744_valid endpointValue6745_valid endpointPass6744_10
theorem atomReplay6744 : Numerics.SpanFeatureBounds (atomOwner ⟨6744,by decide⟩) (atomSpan ⟨6744,by decide⟩) (atomLeft ⟨6744,by decide⟩) (atomRight ⟨6744,by decide⟩) := by
  have hs : atomSpan ⟨6744,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6744,by decide⟩ = (⟨7242101,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6744,by decide⟩ = (⟨27466641,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6744_0_0j0
  · exact n6744_0_0j1
  · exact n6744_0_0j2
  · exact n6744_0_0j3
  · exact n6744_0_0j4
  · exact n6744_0_0j5
  · exact n6744_0_0j6
  · exact n6744_0_0j7
  · exact n6744_0_0j8
  · exact n6744_0_0j9
  · exact n6744_0_0j10
private theorem n6745_0_0j0 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t0
private theorem n6745_0_0j1 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t1
private theorem n6745_0_0j2 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t2
private theorem n6745_0_0j3 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t3
private theorem n6745_0_0j5 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t5
private theorem n6745_0_0j6 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6745_0_0v (fun _ => activeSpan130) n6745_0_0t6
private theorem n6745_0_0j7 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t7
private theorem n6745_0_0j8 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t8
private theorem n6745_0_0j9 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6745_0_0v (by simp) n6745_0_0t9
private theorem n6745_0_0j4 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6745_valid endpointValue6746_valid endpointPass6745_4
private theorem n6745_0_0j10 : SpanFeatureComponent (atomOwner ⟨6745,by decide⟩) 130 (⟨27466641,41943040,by decide,by decide⟩ : ℚ) (⟨92700911,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6745_valid endpointValue6746_valid endpointPass6745_10
theorem atomReplay6745 : Numerics.SpanFeatureBounds (atomOwner ⟨6745,by decide⟩) (atomSpan ⟨6745,by decide⟩) (atomLeft ⟨6745,by decide⟩) (atomRight ⟨6745,by decide⟩) := by
  have hs : atomSpan ⟨6745,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6745,by decide⟩ = (⟨27466641,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6745,by decide⟩ = (⟨92700911,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6745_0_0j0
  · exact n6745_0_0j1
  · exact n6745_0_0j2
  · exact n6745_0_0j3
  · exact n6745_0_0j4
  · exact n6745_0_0j5
  · exact n6745_0_0j6
  · exact n6745_0_0j7
  · exact n6745_0_0j8
  · exact n6745_0_0j9
  · exact n6745_0_0j10
private theorem n6746_0_0j0 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t0
private theorem n6746_0_0j1 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t1
private theorem n6746_0_0j2 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t2
private theorem n6746_0_0j3 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t3
private theorem n6746_0_0j5 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t5
private theorem n6746_0_0j6 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6746_0_0v (fun _ => activeSpan130) n6746_0_0t6
private theorem n6746_0_0j7 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t7
private theorem n6746_0_0j8 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t8
private theorem n6746_0_0j9 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6746_0_0v (by simp) n6746_0_0t9
private theorem n6746_0_0j4 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6746_valid endpointValue6747_valid endpointPass6746_4
private theorem n6746_0_0j10 : SpanFeatureComponent (atomOwner ⟨6746,by decide⟩) 130 (⟨92700911,141557760,by decide,by decide⟩ : ℚ) (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6746_valid endpointValue6747_valid endpointPass6746_10
theorem atomReplay6746 : Numerics.SpanFeatureBounds (atomOwner ⟨6746,by decide⟩) (atomSpan ⟨6746,by decide⟩) (atomLeft ⟨6746,by decide⟩) (atomRight ⟨6746,by decide⟩) := by
  have hs : atomSpan ⟨6746,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6746,by decide⟩ = (⟨92700911,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6746,by decide⟩ = (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6746_0_0j0
  · exact n6746_0_0j1
  · exact n6746_0_0j2
  · exact n6746_0_0j3
  · exact n6746_0_0j4
  · exact n6746_0_0j5
  · exact n6746_0_0j6
  · exact n6746_0_0j7
  · exact n6746_0_0j8
  · exact n6746_0_0j9
  · exact n6746_0_0j10
private theorem n6747_0_0j0 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t0
private theorem n6747_0_0j1 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t1
private theorem n6747_0_0j2 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t2
private theorem n6747_0_0j3 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t3
private theorem n6747_0_0j5 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t5
private theorem n6747_0_0j6 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6747_0_0v (fun _ => activeSpan130) n6747_0_0t6
private theorem n6747_0_0j7 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t7
private theorem n6747_0_0j8 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t8
private theorem n6747_0_0j9 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6747_0_0v (by simp) n6747_0_0t9
private theorem n6747_0_0j4 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6747_valid endpointValue6748_valid endpointPass6747_4
private theorem n6747_0_0j10 : SpanFeatureComponent (atomOwner ⟨6747,by decide⟩) 130 (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) (⟨2145899,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6747_valid endpointValue6748_valid endpointPass6747_10
theorem atomReplay6747 : Numerics.SpanFeatureBounds (atomOwner ⟨6747,by decide⟩) (atomSpan ⟨6747,by decide⟩) (atomLeft ⟨6747,by decide⟩) (atomRight ⟨6747,by decide⟩) := by
  have hs : atomSpan ⟨6747,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6747,by decide⟩ = (⟨3708075421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6747,by decide⟩ = (⟨2145899,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6747_0_0j0
  · exact n6747_0_0j1
  · exact n6747_0_0j2
  · exact n6747_0_0j3
  · exact n6747_0_0j4
  · exact n6747_0_0j5
  · exact n6747_0_0j6
  · exact n6747_0_0j7
  · exact n6747_0_0j8
  · exact n6747_0_0j9
  · exact n6747_0_0j10
private theorem n6748_0_0j0 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t0
private theorem n6748_0_0j1 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t1
private theorem n6748_0_0j2 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t2
private theorem n6748_0_0j3 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t3
private theorem n6748_0_0j5 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t5
private theorem n6748_0_0j6 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6748_0_0v (fun _ => activeSpan130) n6748_0_0t6
private theorem n6748_0_0j7 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t7
private theorem n6748_0_0j8 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t8
private theorem n6748_0_0j9 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6748_0_0v (by simp) n6748_0_0t9
private theorem n6748_0_0j4 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6748_valid endpointValue6749_valid endpointPass6748_4
private theorem n6748_0_0j10 : SpanFeatureComponent (atomOwner ⟨6748,by decide⟩) 130 (⟨2145899,3276800,by decide,by decide⟩ : ℚ) (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6748_valid endpointValue6749_valid endpointPass6748_10
theorem atomReplay6748 : Numerics.SpanFeatureBounds (atomOwner ⟨6748,by decide⟩) (atomSpan ⟨6748,by decide⟩) (atomLeft ⟨6748,by decide⟩) (atomRight ⟨6748,by decide⟩) := by
  have hs : atomSpan ⟨6748,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6748,by decide⟩ = (⟨2145899,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6748,by decide⟩ = (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6748_0_0j0
  · exact n6748_0_0j1
  · exact n6748_0_0j2
  · exact n6748_0_0j3
  · exact n6748_0_0j4
  · exact n6748_0_0j5
  · exact n6748_0_0j6
  · exact n6748_0_0j7
  · exact n6748_0_0j8
  · exact n6748_0_0j9
  · exact n6748_0_0j10
private theorem n6749_0_0j0 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t0
private theorem n6749_0_0j1 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t1
private theorem n6749_0_0j2 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t2
private theorem n6749_0_0j3 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t3
private theorem n6749_0_0j5 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t5
private theorem n6749_0_0j6 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6749_0_0v (fun _ => activeSpan130) n6749_0_0t6
private theorem n6749_0_0j7 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t7
private theorem n6749_0_0j8 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t8
private theorem n6749_0_0j9 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6749_0_0v (by simp) n6749_0_0t9
private theorem n6749_0_0j4 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6749_valid endpointValue6750_valid endpointPass6749_4
private theorem n6749_0_0j10 : SpanFeatureComponent (atomOwner ⟨6749,by decide⟩) 130 (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) (⟨92704669,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6749_valid endpointValue6750_valid endpointPass6749_10
theorem atomReplay6749 : Numerics.SpanFeatureBounds (atomOwner ⟨6749,by decide⟩) (atomSpan ⟨6749,by decide⟩) (atomLeft ⟨6749,by decide⟩) (atomRight ⟨6749,by decide⟩) := by
  have hs : atomSpan ⟨6749,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6749,by decide⟩ = (⟨3708150587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6749,by decide⟩ = (⟨92704669,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6749_0_0j0
  · exact n6749_0_0j1
  · exact n6749_0_0j2
  · exact n6749_0_0j3
  · exact n6749_0_0j4
  · exact n6749_0_0j5
  · exact n6749_0_0j6
  · exact n6749_0_0j7
  · exact n6749_0_0j8
  · exact n6749_0_0j9
  · exact n6749_0_0j10
private theorem n6750_0_0j0 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t0
private theorem n6750_0_0j1 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t1
private theorem n6750_0_0j2 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t2
private theorem n6750_0_0j3 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t3
private theorem n6750_0_0j5 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t5
private theorem n6750_0_0j6 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6750_0_0v (fun _ => activeSpan130) n6750_0_0t6
private theorem n6750_0_0j7 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t7
private theorem n6750_0_0j8 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t8
private theorem n6750_0_0j9 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6750_0_0v (by simp) n6750_0_0t9
private theorem n6750_0_0j4 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6750_valid endpointValue6751_valid endpointPass6750_4
private theorem n6750_0_0j10 : SpanFeatureComponent (atomOwner ⟨6750,by decide⟩) 130 (⟨92704669,141557760,by decide,by decide⟩ : ℚ) (⟨27468311,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6750_valid endpointValue6751_valid endpointPass6750_10
theorem atomReplay6750 : Numerics.SpanFeatureBounds (atomOwner ⟨6750,by decide⟩) (atomSpan ⟨6750,by decide⟩) (atomLeft ⟨6750,by decide⟩) (atomRight ⟨6750,by decide⟩) := by
  have hs : atomSpan ⟨6750,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6750,by decide⟩ = (⟨92704669,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6750,by decide⟩ = (⟨27468311,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6750_0_0j0
  · exact n6750_0_0j1
  · exact n6750_0_0j2
  · exact n6750_0_0j3
  · exact n6750_0_0j4
  · exact n6750_0_0j5
  · exact n6750_0_0j6
  · exact n6750_0_0j7
  · exact n6750_0_0j8
  · exact n6750_0_0j9
  · exact n6750_0_0j10
private theorem n6751_0_0j0 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t0
private theorem n6751_0_0j1 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t1
private theorem n6751_0_0j2 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t2
private theorem n6751_0_0j3 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t3
private theorem n6751_0_0j5 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t5
private theorem n6751_0_0j6 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6751_0_0v (fun _ => activeSpan130) n6751_0_0t6
private theorem n6751_0_0j7 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t7
private theorem n6751_0_0j8 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t8
private theorem n6751_0_0j9 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6751_0_0v (by simp) n6751_0_0t9
private theorem n6751_0_0j4 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6751_valid endpointValue6752_valid endpointPass6751_4
private theorem n6751_0_0j10 : SpanFeatureComponent (atomOwner ⟨6751,by decide⟩) 130 (⟨27468311,41943040,by decide,by decide⟩ : ℚ) (⟨113167,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6751_valid endpointValue6752_valid endpointPass6751_10
theorem atomReplay6751 : Numerics.SpanFeatureBounds (atomOwner ⟨6751,by decide⟩) (atomSpan ⟨6751,by decide⟩) (atomLeft ⟨6751,by decide⟩) (atomRight ⟨6751,by decide⟩) := by
  have hs : atomSpan ⟨6751,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6751,by decide⟩ = (⟨27468311,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6751,by decide⟩ = (⟨113167,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6751_0_0j0
  · exact n6751_0_0j1
  · exact n6751_0_0j2
  · exact n6751_0_0j3
  · exact n6751_0_0j4
  · exact n6751_0_0j5
  · exact n6751_0_0j6
  · exact n6751_0_0j7
  · exact n6751_0_0j8
  · exact n6751_0_0j9
  · exact n6751_0_0j10

theorem replayPart210 : CoversIndices AtomReplayed 6720 6752 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6720 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6720
  · intro h
    exact atomReplay6721
  · intro h
    exact atomReplay6722
  · intro h
    exact atomReplay6723
  · intro h
    exact atomReplay6724
  · intro h
    exact atomReplay6725
  · intro h
    exact atomReplay6726
  · intro h
    exact atomReplay6727
  · intro h
    exact atomReplay6728
  · intro h
    exact atomReplay6729
  · intro h
    exact atomReplay6730
  · intro h
    exact atomReplay6731
  · intro h
    exact atomReplay6732
  · intro h
    exact atomReplay6733
  · intro h
    exact atomReplay6734
  · intro h
    exact atomReplay6735
  · intro h
    exact atomReplay6736
  · intro h
    exact atomReplay6737
  · intro h
    exact atomReplay6738
  · intro h
    exact atomReplay6739
  · intro h
    exact atomReplay6740
  · intro h
    exact atomReplay6741
  · intro h
    exact atomReplay6742
  · intro h
    exact atomReplay6743
  · intro h
    exact atomReplay6744
  · intro h
    exact atomReplay6745
  · intro h
    exact atomReplay6746
  · intro h
    exact atomReplay6747
  · intro h
    exact atomReplay6748
  · intro h
    exact atomReplay6749
  · intro h
    exact atomReplay6750
  · intro h
    exact atomReplay6751
end Frankl.CertificateFeature
