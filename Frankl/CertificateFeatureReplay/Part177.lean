import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part177
import Frankl.CertificateFeatureReplay.Part175
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5664_0_0j0 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t0
private theorem n5664_0_0j1 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t1
private theorem n5664_0_0j2 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t2
private theorem n5664_0_0j3 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t3
private theorem n5664_0_0j5 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t5
private theorem n5664_0_0j6 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5664_0_0v (fun _ => activeSpan129) n5664_0_0t6
private theorem n5664_0_0j7 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t7
private theorem n5664_0_0j8 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t8
private theorem n5664_0_0j9 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5664_0_0v (by simp) n5664_0_0t9
private theorem n5664_0_0j4 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5664_valid endpointValue5665_valid endpointPass5664_4
private theorem n5664_0_0j10 : SpanFeatureComponent (atomOwner ⟨5664,by decide⟩) 129 (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) (⟨135499017,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5664_valid endpointValue5665_valid endpointPass5664_10
theorem atomReplay5664 : Numerics.SpanFeatureBounds (atomOwner ⟨5664,by decide⟩) (atomSpan ⟨5664,by decide⟩) (atomLeft ⟨5664,by decide⟩) (atomRight ⟨5664,by decide⟩) := by
  have hs : atomSpan ⟨5664,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5664,by decide⟩ = (⟨5853482651,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5664,by decide⟩ = (⟨135499017,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5664_0_0j0
  · exact n5664_0_0j1
  · exact n5664_0_0j2
  · exact n5664_0_0j3
  · exact n5664_0_0j4
  · exact n5664_0_0j5
  · exact n5664_0_0j6
  · exact n5664_0_0j7
  · exact n5664_0_0j8
  · exact n5664_0_0j9
  · exact n5664_0_0j10
private theorem n5665_0_0j0 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t0
private theorem n5665_0_0j1 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t1
private theorem n5665_0_0j2 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t2
private theorem n5665_0_0j3 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t3
private theorem n5665_0_0j5 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t5
private theorem n5665_0_0j6 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5665_0_0v (fun _ => activeSpan129) n5665_0_0t6
private theorem n5665_0_0j7 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t7
private theorem n5665_0_0j8 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t8
private theorem n5665_0_0j9 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5665_0_0v (by simp) n5665_0_0t9
private theorem n5665_0_0j4 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5665_valid endpointValue5666_valid endpointPass5665_4
private theorem n5665_0_0j10 : SpanFeatureComponent (atomOwner ⟨5665,by decide⟩) 129 (⟨135499017,209715200,by decide,by decide⟩ : ℚ) (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5665_valid endpointValue5666_valid endpointPass5665_10
theorem atomReplay5665 : Numerics.SpanFeatureBounds (atomOwner ⟨5665,by decide⟩) (atomSpan ⟨5665,by decide⟩) (atomLeft ⟨5665,by decide⟩) (atomRight ⟨5665,by decide⟩) := by
  have hs : atomSpan ⟨5665,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5665,by decide⟩ = (⟨135499017,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5665,by decide⟩ = (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5665_0_0j0
  · exact n5665_0_0j1
  · exact n5665_0_0j2
  · exact n5665_0_0j3
  · exact n5665_0_0j4
  · exact n5665_0_0j5
  · exact n5665_0_0j6
  · exact n5665_0_0j7
  · exact n5665_0_0j8
  · exact n5665_0_0j9
  · exact n5665_0_0j10
private theorem n5666_0_0j0 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t0
private theorem n5666_0_0j1 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t1
private theorem n5666_0_0j2 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t2
private theorem n5666_0_0j3 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t3
private theorem n5666_0_0j5 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t5
private theorem n5666_0_0j6 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5666_0_0v (fun _ => activeSpan129) n5666_0_0t6
private theorem n5666_0_0j7 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t7
private theorem n5666_0_0j8 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t8
private theorem n5666_0_0j9 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5666_0_0v (by simp) n5666_0_0t9
private theorem n5666_0_0j4 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5666_valid endpointValue5667_valid endpointPass5666_4
private theorem n5666_0_0j10 : SpanFeatureComponent (atomOwner ⟨5666,by decide⟩) 129 (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) (⟨18292837,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5666_valid endpointValue5667_valid endpointPass5666_10
theorem atomReplay5666 : Numerics.SpanFeatureBounds (atomOwner ⟨5666,by decide⟩) (atomSpan ⟨5666,by decide⟩) (atomLeft ⟨5666,by decide⟩) (atomRight ⟨5666,by decide⟩) := by
  have hs : atomSpan ⟨5666,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5666,by decide⟩ = (⟨29268162989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5666,by decide⟩ = (⟨18292837,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5666_0_0j0
  · exact n5666_0_0j1
  · exact n5666_0_0j2
  · exact n5666_0_0j3
  · exact n5666_0_0j4
  · exact n5666_0_0j5
  · exact n5666_0_0j6
  · exact n5666_0_0j7
  · exact n5666_0_0j8
  · exact n5666_0_0j9
  · exact n5666_0_0j10
private theorem n5667_0_0j0 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t0
private theorem n5667_0_0j1 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t1
private theorem n5667_0_0j2 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t2
private theorem n5667_0_0j3 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t3
private theorem n5667_0_0j5 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t5
private theorem n5667_0_0j6 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5667_0_0v (fun _ => activeSpan129) n5667_0_0t6
private theorem n5667_0_0j7 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t7
private theorem n5667_0_0j8 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t8
private theorem n5667_0_0j9 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5667_0_0v (by simp) n5667_0_0t9
private theorem n5667_0_0j4 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5667_valid endpointValue5668_valid endpointPass5667_4
private theorem n5667_0_0j10 : SpanFeatureComponent (atomOwner ⟨5667,by decide⟩) 129 (⟨18292837,28311552,by decide,by decide⟩ : ℚ) (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5667_valid endpointValue5668_valid endpointPass5667_10
theorem atomReplay5667 : Numerics.SpanFeatureBounds (atomOwner ⟨5667,by decide⟩) (atomSpan ⟨5667,by decide⟩) (atomLeft ⟨5667,by decide⟩) (atomRight ⟨5667,by decide⟩) := by
  have hs : atomSpan ⟨5667,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5667,by decide⟩ = (⟨18292837,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5667,by decide⟩ = (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5667_0_0j0
  · exact n5667_0_0j1
  · exact n5667_0_0j2
  · exact n5667_0_0j3
  · exact n5667_0_0j4
  · exact n5667_0_0j5
  · exact n5667_0_0j6
  · exact n5667_0_0j7
  · exact n5667_0_0j8
  · exact n5667_0_0j9
  · exact n5667_0_0j10
private theorem n5668_0_0j0 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t0
private theorem n5668_0_0j1 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t1
private theorem n5668_0_0j2 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t2
private theorem n5668_0_0j3 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t3
private theorem n5668_0_0j5 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t5
private theorem n5668_0_0j6 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5668_0_0v (fun _ => activeSpan129) n5668_0_0t6
private theorem n5668_0_0j7 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t7
private theorem n5668_0_0j8 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t8
private theorem n5668_0_0j9 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5668_0_0v (by simp) n5668_0_0t9
private theorem n5668_0_0j4 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5668_valid endpointValue5669_valid endpointPass5668_4
private theorem n5668_0_0j10 : SpanFeatureComponent (atomOwner ⟨5668,by decide⟩) 129 (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5668_valid endpointValue5669_valid endpointPass5668_10
theorem atomReplay5668 : Numerics.SpanFeatureBounds (atomOwner ⟨5668,by decide⟩) (atomSpan ⟨5668,by decide⟩) (atomLeft ⟨5668,by decide⟩) (atomRight ⟨5668,by decide⟩) := by
  have hs : atomSpan ⟨5668,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5668,by decide⟩ = (⟨1084033937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5668,by decide⟩ = (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5668_0_0j0
  · exact n5668_0_0j1
  · exact n5668_0_0j2
  · exact n5668_0_0j3
  · exact n5668_0_0j4
  · exact n5668_0_0j5
  · exact n5668_0_0j6
  · exact n5668_0_0j7
  · exact n5668_0_0j8
  · exact n5668_0_0j9
  · exact n5668_0_0j10
private theorem n5669_0_0j0 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t0
private theorem n5669_0_0j1 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t1
private theorem n5669_0_0j2 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t2
private theorem n5669_0_0j3 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t3
private theorem n5669_0_0j5 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t5
private theorem n5669_0_0j6 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5669_0_0v (fun _ => activeSpan129) n5669_0_0t6
private theorem n5669_0_0j7 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t7
private theorem n5669_0_0j8 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t8
private theorem n5669_0_0j9 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5669_0_0v (by simp) n5669_0_0t9
private theorem n5669_0_0j4 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5669_valid endpointValue5670_valid endpointPass5669_4
private theorem n5669_0_0j10 : SpanFeatureComponent (atomOwner ⟨5669,by decide⟩) 129 (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5669_valid endpointValue5670_valid endpointPass5669_10
theorem atomReplay5669 : Numerics.SpanFeatureBounds (atomOwner ⟨5669,by decide⟩) (atomSpan ⟨5669,by decide⟩) (atomLeft ⟨5669,by decide⟩) (atomRight ⟨5669,by decide⟩) := by
  have hs : atomSpan ⟨5669,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5669,by decide⟩ = (⟨731732357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5669,by decide⟩ = (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5669_0_0j0
  · exact n5669_0_0j1
  · exact n5669_0_0j2
  · exact n5669_0_0j3
  · exact n5669_0_0j4
  · exact n5669_0_0j5
  · exact n5669_0_0j6
  · exact n5669_0_0j7
  · exact n5669_0_0j8
  · exact n5669_0_0j9
  · exact n5669_0_0j10
private theorem n5670_0_0j0 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t0
private theorem n5670_0_0j1 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t1
private theorem n5670_0_0j2 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t2
private theorem n5670_0_0j3 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t3
private theorem n5670_0_0j5 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t5
private theorem n5670_0_0j6 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5670_0_0v (fun _ => activeSpan129) n5670_0_0t6
private theorem n5670_0_0j7 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t7
private theorem n5670_0_0j8 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t8
private theorem n5670_0_0j9 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5670_0_0v (by simp) n5670_0_0t9
private theorem n5670_0_0j4 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5670_valid endpointValue5671_valid endpointPass5670_4
private theorem n5670_0_0j10 : SpanFeatureComponent (atomOwner ⟨5670,by decide⟩) 129 (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) (⟨264667,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5670_valid endpointValue5671_valid endpointPass5670_10
theorem atomReplay5670 : Numerics.SpanFeatureBounds (atomOwner ⟨5670,by decide⟩) (atomSpan ⟨5670,by decide⟩) (atomLeft ⟨5670,by decide⟩) (atomRight ⟨5670,by decide⟩) := by
  have hs : atomSpan ⟨5670,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5670,by decide⟩ = (⟨29269673137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5670,by decide⟩ = (⟨264667,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5670_0_0j0
  · exact n5670_0_0j1
  · exact n5670_0_0j2
  · exact n5670_0_0j3
  · exact n5670_0_0j4
  · exact n5670_0_0j5
  · exact n5670_0_0j6
  · exact n5670_0_0j7
  · exact n5670_0_0j8
  · exact n5670_0_0j9
  · exact n5670_0_0j10
private theorem n5671_0_0j0 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t0
private theorem n5671_0_0j1 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t1
private theorem n5671_0_0j2 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t2
private theorem n5671_0_0j3 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t3
private theorem n5671_0_0j5 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t5
private theorem n5671_0_0j6 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5671_0_0v (fun _ => activeSpan129) n5671_0_0t6
private theorem n5671_0_0j7 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t7
private theorem n5671_0_0j8 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t8
private theorem n5671_0_0j9 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5671_0_0v (by simp) n5671_0_0t9
private theorem n5671_0_0j4 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5671_valid endpointValue5672_valid endpointPass5671_4
private theorem n5671_0_0j10 : SpanFeatureComponent (atomOwner ⟨5671,by decide⟩) 129 (⟨264667,409600,by decide,by decide⟩ : ℚ) (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5671_valid endpointValue5672_valid endpointPass5671_10
theorem atomReplay5671 : Numerics.SpanFeatureBounds (atomOwner ⟨5671,by decide⟩) (atomSpan ⟨5671,by decide⟩) (atomLeft ⟨5671,by decide⟩) (atomRight ⟨5671,by decide⟩) := by
  have hs : atomSpan ⟨5671,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5671,by decide⟩ = (⟨264667,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5671,by decide⟩ = (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5671_0_0j0
  · exact n5671_0_0j1
  · exact n5671_0_0j2
  · exact n5671_0_0j3
  · exact n5671_0_0j4
  · exact n5671_0_0j5
  · exact n5671_0_0j6
  · exact n5671_0_0j7
  · exact n5671_0_0j8
  · exact n5671_0_0j9
  · exact n5671_0_0j10
private theorem n5672_0_0j0 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t0
private theorem n5672_0_0j1 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t1
private theorem n5672_0_0j2 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t2
private theorem n5672_0_0j3 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t3
private theorem n5672_0_0j5 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t5
private theorem n5672_0_0j6 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5672_0_0v (fun _ => activeSpan129) n5672_0_0t6
private theorem n5672_0_0j7 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t7
private theorem n5672_0_0j8 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t8
private theorem n5672_0_0j9 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5672_0_0v (by simp) n5672_0_0t9
private theorem n5672_0_0j4 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5672_valid endpointValue5673_valid endpointPass5672_4
private theorem n5672_0_0j10 : SpanFeatureComponent (atomOwner ⟨5672,by decide⟩) 129 (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5672_valid endpointValue5673_valid endpointPass5672_10
theorem atomReplay5672 : Numerics.SpanFeatureBounds (atomOwner ⟨5672,by decide⟩) (atomSpan ⟨5672,by decide⟩) (atomLeft ⟨5672,by decide⟩) (atomRight ⟨5672,by decide⟩) := by
  have hs : atomSpan ⟨5672,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5672,by decide⟩ = (⟨5854086691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5672,by decide⟩ = (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5672_0_0j0
  · exact n5672_0_0j1
  · exact n5672_0_0j2
  · exact n5672_0_0j3
  · exact n5672_0_0j4
  · exact n5672_0_0j5
  · exact n5672_0_0j6
  · exact n5672_0_0j7
  · exact n5672_0_0j8
  · exact n5672_0_0j9
  · exact n5672_0_0j10
private theorem n5673_0_0j0 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t0
private theorem n5673_0_0j1 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t1
private theorem n5673_0_0j2 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t2
private theorem n5673_0_0j3 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t3
private theorem n5673_0_0j5 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t5
private theorem n5673_0_0j6 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5673_0_0v (fun _ => activeSpan129) n5673_0_0t6
private theorem n5673_0_0j7 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t7
private theorem n5673_0_0j8 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t8
private theorem n5673_0_0j9 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5673_0_0v (by simp) n5673_0_0t9
private theorem n5673_0_0j4 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5673_valid endpointValue5674_valid endpointPass5673_4
private theorem n5673_0_0j10 : SpanFeatureComponent (atomOwner ⟨5673,by decide⟩) 129 (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) (⟨216823683,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5673_valid endpointValue5674_valid endpointPass5673_10
theorem atomReplay5673 : Numerics.SpanFeatureBounds (atomOwner ⟨5673,by decide⟩) (atomSpan ⟨5673,by decide⟩) (atomLeft ⟨5673,by decide⟩) (atomRight ⟨5673,by decide⟩) := by
  have hs : atomSpan ⟨5673,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5673,by decide⟩ = (⟨3658851863,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5673,by decide⟩ = (⟨216823683,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5673_0_0j0
  · exact n5673_0_0j1
  · exact n5673_0_0j2
  · exact n5673_0_0j3
  · exact n5673_0_0j4
  · exact n5673_0_0j5
  · exact n5673_0_0j6
  · exact n5673_0_0j7
  · exact n5673_0_0j8
  · exact n5673_0_0j9
  · exact n5673_0_0j10
private theorem n5674_0_0j0 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t0
private theorem n5674_0_0j1 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t1
private theorem n5674_0_0j2 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t2
private theorem n5674_0_0j3 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t3
private theorem n5674_0_0j5 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t5
private theorem n5674_0_0j6 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5674_0_0v (fun _ => activeSpan129) n5674_0_0t6
private theorem n5674_0_0j7 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t7
private theorem n5674_0_0j8 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t8
private theorem n5674_0_0j9 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5674_0_0v (by simp) n5674_0_0t9
private theorem n5674_0_0j4 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5674_valid endpointValue5675_valid endpointPass5674_4
private theorem n5674_0_0j10 : SpanFeatureComponent (atomOwner ⟨5674,by decide⟩) 129 (⟨216823683,335544320,by decide,by decide⟩ : ℚ) (⟨457368443,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5674_valid endpointValue5675_valid endpointPass5674_10
theorem atomReplay5674 : Numerics.SpanFeatureBounds (atomOwner ⟨5674,by decide⟩) (atomSpan ⟨5674,by decide⟩) (atomLeft ⟨5674,by decide⟩) (atomRight ⟨5674,by decide⟩) := by
  have hs : atomSpan ⟨5674,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5674,by decide⟩ = (⟨216823683,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5674,by decide⟩ = (⟨457368443,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5674_0_0j0
  · exact n5674_0_0j1
  · exact n5674_0_0j2
  · exact n5674_0_0j3
  · exact n5674_0_0j4
  · exact n5674_0_0j5
  · exact n5674_0_0j6
  · exact n5674_0_0j7
  · exact n5674_0_0j8
  · exact n5674_0_0j9
  · exact n5674_0_0j10
private theorem n5675_0_0j0 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t0
private theorem n5675_0_0j1 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t1
private theorem n5675_0_0j2 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t2
private theorem n5675_0_0j3 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t3
private theorem n5675_0_0j5 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t5
private theorem n5675_0_0j6 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5675_0_0v (fun _ => activeSpan129) n5675_0_0t6
private theorem n5675_0_0j7 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t7
private theorem n5675_0_0j8 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t8
private theorem n5675_0_0j9 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5675_0_0v (by simp) n5675_0_0t9
private theorem n5675_0_0j4 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5675_valid endpointValue5676_valid endpointPass5675_4
private theorem n5675_0_0j10 : SpanFeatureComponent (atomOwner ⟨5675,by decide⟩) 129 (⟨457368443,707788800,by decide,by decide⟩ : ℚ) (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5675_valid endpointValue5676_valid endpointPass5675_10
theorem atomReplay5675 : Numerics.SpanFeatureBounds (atomOwner ⟨5675,by decide⟩) (atomSpan ⟨5675,by decide⟩) (atomLeft ⟨5675,by decide⟩) (atomRight ⟨5675,by decide⟩) := by
  have hs : atomSpan ⟨5675,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5675,by decide⟩ = (⟨457368443,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5675,by decide⟩ = (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5675_0_0j0
  · exact n5675_0_0j1
  · exact n5675_0_0j2
  · exact n5675_0_0j3
  · exact n5675_0_0j4
  · exact n5675_0_0j5
  · exact n5675_0_0j6
  · exact n5675_0_0j7
  · exact n5675_0_0j8
  · exact n5675_0_0j9
  · exact n5675_0_0j10
private theorem n5676_0_0j0 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t0
private theorem n5676_0_0j1 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t1
private theorem n5676_0_0j2 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t2
private theorem n5676_0_0j3 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t3
private theorem n5676_0_0j5 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t5
private theorem n5676_0_0j6 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5676_0_0v (fun _ => activeSpan129) n5676_0_0t6
private theorem n5676_0_0j7 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t7
private theorem n5676_0_0j8 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t8
private theorem n5676_0_0j9 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5676_0_0v (by simp) n5676_0_0t9
private theorem n5676_0_0j4 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5676_valid endpointValue5677_valid endpointPass5676_4
private theorem n5676_0_0j10 : SpanFeatureComponent (atomOwner ⟨5676,by decide⟩) 129 (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) (⟨27104027,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5676_valid endpointValue5677_valid endpointPass5676_10
theorem atomReplay5676 : Numerics.SpanFeatureBounds (atomOwner ⟨5676,by decide⟩) (atomSpan ⟨5676,by decide⟩) (atomLeft ⟨5676,by decide⟩) (atomRight ⟨5676,by decide⟩) := by
  have hs : atomSpan ⟨5676,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5676,by decide⟩ = (⟨29271964339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5676,by decide⟩ = (⟨27104027,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5676_0_0j0
  · exact n5676_0_0j1
  · exact n5676_0_0j2
  · exact n5676_0_0j3
  · exact n5676_0_0j4
  · exact n5676_0_0j5
  · exact n5676_0_0j6
  · exact n5676_0_0j7
  · exact n5676_0_0j8
  · exact n5676_0_0j9
  · exact n5676_0_0j10
private theorem n5677_0_0j0 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t0
private theorem n5677_0_0j1 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t1
private theorem n5677_0_0j2 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t2
private theorem n5677_0_0j3 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t3
private theorem n5677_0_0j5 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t5
private theorem n5677_0_0j6 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5677_0_0v (fun _ => activeSpan129) n5677_0_0t6
private theorem n5677_0_0j7 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t7
private theorem n5677_0_0j8 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t8
private theorem n5677_0_0j9 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5677_0_0v (by simp) n5677_0_0t9
private theorem n5677_0_0j4 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5677_valid endpointValue5678_valid endpointPass5677_4
private theorem n5677_0_0j10 : SpanFeatureComponent (atomOwner ⟨5677,by decide⟩) 129 (⟨27104027,41943040,by decide,by decide⟩ : ℚ) (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5677_valid endpointValue5678_valid endpointPass5677_10
theorem atomReplay5677 : Numerics.SpanFeatureBounds (atomOwner ⟨5677,by decide⟩) (atomSpan ⟨5677,by decide⟩) (atomLeft ⟨5677,by decide⟩) (atomRight ⟨5677,by decide⟩) := by
  have hs : atomSpan ⟨5677,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5677,by decide⟩ = (⟨27104027,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5677,by decide⟩ = (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5677_0_0j0
  · exact n5677_0_0j1
  · exact n5677_0_0j2
  · exact n5677_0_0j3
  · exact n5677_0_0j4
  · exact n5677_0_0j5
  · exact n5677_0_0j6
  · exact n5677_0_0j7
  · exact n5677_0_0j8
  · exact n5677_0_0j9
  · exact n5677_0_0j10
private theorem n5678_0_0j0 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t0
private theorem n5678_0_0j1 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t1
private theorem n5678_0_0j2 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t2
private theorem n5678_0_0j3 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t3
private theorem n5678_0_0j5 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t5
private theorem n5678_0_0j6 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5678_0_0v (fun _ => activeSpan129) n5678_0_0t6
private theorem n5678_0_0j7 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t7
private theorem n5678_0_0j8 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t8
private theorem n5678_0_0j9 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5678_0_0v (by simp) n5678_0_0t9
private theorem n5678_0_0j4 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5678_valid endpointValue5679_valid endpointPass5678_4
private theorem n5678_0_0j10 : SpanFeatureComponent (atomOwner ⟨5678,by decide⟩) 129 (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) (⟨11434813,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5678_valid endpointValue5679_valid endpointPass5678_10
theorem atomReplay5678 : Numerics.SpanFeatureBounds (atomOwner ⟨5678,by decide⟩) (atomSpan ⟨5678,by decide⟩) (atomLeft ⟨5678,by decide⟩) (atomRight ⟨5678,by decide⟩) := by
  have hs : atomSpan ⟨5678,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5678,by decide⟩ = (⟨29272734809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5678,by decide⟩ = (⟨11434813,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5678_0_0j0
  · exact n5678_0_0j1
  · exact n5678_0_0j2
  · exact n5678_0_0j3
  · exact n5678_0_0j4
  · exact n5678_0_0j5
  · exact n5678_0_0j6
  · exact n5678_0_0j7
  · exact n5678_0_0j8
  · exact n5678_0_0j9
  · exact n5678_0_0j10
private theorem n5679_0_0j0 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t0
private theorem n5679_0_0j1 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t1
private theorem n5679_0_0j2 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t2
private theorem n5679_0_0j3 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t3
private theorem n5679_0_0j5 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t5
private theorem n5679_0_0j6 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5679_0_0v (fun _ => activeSpan129) n5679_0_0t6
private theorem n5679_0_0j7 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t7
private theorem n5679_0_0j8 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t8
private theorem n5679_0_0j9 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5679_0_0v (by simp) n5679_0_0t9
private theorem n5679_0_0j4 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5679_valid endpointValue5680_valid endpointPass5679_4
private theorem n5679_0_0j10 : SpanFeatureComponent (atomOwner ⟨5679,by decide⟩) 129 (⟨11434813,17694720,by decide,by decide⟩ : ℚ) (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5679_valid endpointValue5680_valid endpointPass5679_10
theorem atomReplay5679 : Numerics.SpanFeatureBounds (atomOwner ⟨5679,by decide⟩) (atomSpan ⟨5679,by decide⟩) (atomLeft ⟨5679,by decide⟩) (atomRight ⟨5679,by decide⟩) := by
  have hs : atomSpan ⟨5679,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5679,by decide⟩ = (⟨11434813,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5679,by decide⟩ = (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5679_0_0j0
  · exact n5679_0_0j1
  · exact n5679_0_0j2
  · exact n5679_0_0j3
  · exact n5679_0_0j4
  · exact n5679_0_0j5
  · exact n5679_0_0j6
  · exact n5679_0_0j7
  · exact n5679_0_0j8
  · exact n5679_0_0j9
  · exact n5679_0_0j10
private theorem n5680_0_0j0 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t0
private theorem n5680_0_0j1 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t1
private theorem n5680_0_0j2 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t2
private theorem n5680_0_0j3 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t3
private theorem n5680_0_0j5 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t5
private theorem n5680_0_0j6 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5680_0_0v (fun _ => activeSpan129) n5680_0_0t6
private theorem n5680_0_0j7 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t7
private theorem n5680_0_0j8 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t8
private theorem n5680_0_0j9 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5680_0_0v (by simp) n5680_0_0t9
private theorem n5680_0_0j4 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5680_valid endpointValue5681_valid endpointPass5680_4
private theorem n5680_0_0j10 : SpanFeatureComponent (atomOwner ⟨5680,by decide⟩) 129 (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5680_valid endpointValue5681_valid endpointPass5680_10
theorem atomReplay5680 : Numerics.SpanFeatureBounds (atomOwner ⟨5680,by decide⟩) (atomSpan ⟨5680,by decide⟩) (atomLeft ⟨5680,by decide⟩) (atomRight ⟨5680,by decide⟩) := by
  have hs : atomSpan ⟨5680,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5680,by decide⟩ = (⟨1084204021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5680,by decide⟩ = (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5680_0_0j0
  · exact n5680_0_0j1
  · exact n5680_0_0j2
  · exact n5680_0_0j3
  · exact n5680_0_0j4
  · exact n5680_0_0j5
  · exact n5680_0_0j6
  · exact n5680_0_0j7
  · exact n5680_0_0j8
  · exact n5680_0_0j9
  · exact n5680_0_0j10
private theorem n5681_0_0j0 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t0
private theorem n5681_0_0j1 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t1
private theorem n5681_0_0j2 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t2
private theorem n5681_0_0j3 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t3
private theorem n5681_0_0j5 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t5
private theorem n5681_0_0j6 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5681_0_0v (fun _ => activeSpan129) n5681_0_0t6
private theorem n5681_0_0j7 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t7
private theorem n5681_0_0j8 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t8
private theorem n5681_0_0j9 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5681_0_0v (by simp) n5681_0_0t9
private theorem n5681_0_0j4 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5681_valid endpointValue5682_valid endpointPass5681_4
private theorem n5681_0_0j10 : SpanFeatureComponent (atomOwner ⟨5681,by decide⟩) 129 (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5681_valid endpointValue5682_valid endpointPass5681_10
theorem atomReplay5681 : Numerics.SpanFeatureBounds (atomOwner ⟨5681,by decide⟩) (atomSpan ⟨5681,by decide⟩) (atomLeft ⟨5681,by decide⟩) (atomRight ⟨5681,by decide⟩) := by
  have hs : atomSpan ⟨5681,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5681,by decide⟩ = (⟨3659237083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5681,by decide⟩ = (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5681_0_0j0
  · exact n5681_0_0j1
  · exact n5681_0_0j2
  · exact n5681_0_0j3
  · exact n5681_0_0j4
  · exact n5681_0_0j5
  · exact n5681_0_0j6
  · exact n5681_0_0j7
  · exact n5681_0_0j8
  · exact n5681_0_0j9
  · exact n5681_0_0j10
private theorem n5682_0_0j0 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t0
private theorem n5682_0_0j1 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t1
private theorem n5682_0_0j2 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t2
private theorem n5682_0_0j3 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t3
private theorem n5682_0_0j5 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t5
private theorem n5682_0_0j6 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5682_0_0v (fun _ => activeSpan129) n5682_0_0t6
private theorem n5682_0_0j7 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t7
private theorem n5682_0_0j8 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t8
private theorem n5682_0_0j9 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5682_0_0v (by simp) n5682_0_0t9
private theorem n5682_0_0j4 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5682_valid endpointValue5683_valid endpointPass5682_4
private theorem n5682_0_0j10 : SpanFeatureComponent (atomOwner ⟨5682,by decide⟩) 129 (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) (⟨16941363,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5682_valid endpointValue5683_valid endpointPass5682_10
theorem atomReplay5682 : Numerics.SpanFeatureBounds (atomOwner ⟨5682,by decide⟩) (atomSpan ⟨5682,by decide⟩) (atomLeft ⟨5682,by decide⟩) (atomRight ⟨5682,by decide⟩) := by
  have hs : atomSpan ⟨5682,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5682,by decide⟩ = (⟨5854857113,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5682,by decide⟩ = (⟨16941363,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5682_0_0j0
  · exact n5682_0_0j1
  · exact n5682_0_0j2
  · exact n5682_0_0j3
  · exact n5682_0_0j4
  · exact n5682_0_0j5
  · exact n5682_0_0j6
  · exact n5682_0_0j7
  · exact n5682_0_0j8
  · exact n5682_0_0j9
  · exact n5682_0_0j10
private theorem n5683_0_0j0 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t0
private theorem n5683_0_0j1 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t1
private theorem n5683_0_0j2 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t2
private theorem n5683_0_0j3 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t3
private theorem n5683_0_0j5 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t5
private theorem n5683_0_0j6 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5683_0_0v (fun _ => activeSpan129) n5683_0_0t6
private theorem n5683_0_0j7 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t7
private theorem n5683_0_0j8 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t8
private theorem n5683_0_0j9 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5683_0_0v (by simp) n5683_0_0t9
private theorem n5683_0_0j4 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5683_valid endpointValue5684_valid endpointPass5683_4
private theorem n5683_0_0j10 : SpanFeatureComponent (atomOwner ⟨5683,by decide⟩) 129 (⟨16941363,26214400,by decide,by decide⟩ : ℚ) (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5683_valid endpointValue5684_valid endpointPass5683_10
theorem atomReplay5683 : Numerics.SpanFeatureBounds (atomOwner ⟨5683,by decide⟩) (atomSpan ⟨5683,by decide⟩) (atomLeft ⟨5683,by decide⟩) (atomRight ⟨5683,by decide⟩) := by
  have hs : atomSpan ⟨5683,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5683,by decide⟩ = (⟨16941363,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5683,by decide⟩ = (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5683_0_0j0
  · exact n5683_0_0j1
  · exact n5683_0_0j2
  · exact n5683_0_0j3
  · exact n5683_0_0j4
  · exact n5683_0_0j5
  · exact n5683_0_0j6
  · exact n5683_0_0j7
  · exact n5683_0_0j8
  · exact n5683_0_0j9
  · exact n5683_0_0j10
private theorem n5684_0_0j0 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t0
private theorem n5684_0_0j1 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t1
private theorem n5684_0_0j2 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t2
private theorem n5684_0_0j3 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t3
private theorem n5684_0_0j5 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t5
private theorem n5684_0_0j6 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5684_0_0v (fun _ => activeSpan129) n5684_0_0t6
private theorem n5684_0_0j7 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t7
private theorem n5684_0_0j8 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t8
private theorem n5684_0_0j9 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5684_0_0v (by simp) n5684_0_0t9
private theorem n5684_0_0j4 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5684_valid endpointValue5685_valid endpointPass5684_4
private theorem n5684_0_0j10 : SpanFeatureComponent (atomOwner ⟨5684,by decide⟩) 129 (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5684_valid endpointValue5685_valid endpointPass5684_10
theorem atomReplay5684 : Numerics.SpanFeatureBounds (atomOwner ⟨5684,by decide⟩) (atomSpan ⟨5684,by decide⟩) (atomLeft ⟨5684,by decide⟩) (atomRight ⟨5684,by decide⟩) := by
  have hs : atomSpan ⟨5684,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5684,by decide⟩ = (⟨5855013151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5684,by decide⟩ = (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5684_0_0j0
  · exact n5684_0_0j1
  · exact n5684_0_0j2
  · exact n5684_0_0j3
  · exact n5684_0_0j4
  · exact n5684_0_0j5
  · exact n5684_0_0j6
  · exact n5684_0_0j7
  · exact n5684_0_0j8
  · exact n5684_0_0j9
  · exact n5684_0_0j10
private theorem n5685_0_0j0 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t0
private theorem n5685_0_0j1 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t1
private theorem n5685_0_0j2 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t2
private theorem n5685_0_0j3 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t3
private theorem n5685_0_0j5 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t5
private theorem n5685_0_0j6 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5685_0_0v (fun _ => activeSpan129) n5685_0_0t6
private theorem n5685_0_0j7 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t7
private theorem n5685_0_0j8 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t8
private theorem n5685_0_0j9 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5685_0_0v (by simp) n5685_0_0t9
private theorem n5685_0_0j4 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5685_valid endpointValue5686_valid endpointPass5685_4
private theorem n5685_0_0j10 : SpanFeatureComponent (atomOwner ⟨5685,by decide⟩) 129 (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5685_valid endpointValue5686_valid endpointPass5685_10
theorem atomReplay5685 : Numerics.SpanFeatureBounds (atomOwner ⟨5685,by decide⟩) (atomSpan ⟨5685,by decide⟩) (atomLeft ⟨5685,by decide⟩) (atomRight ⟨5685,by decide⟩) := by
  have hs : atomSpan ⟨5685,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5685,by decide⟩ = (⟨3659432129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5685,by decide⟩ = (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5685_0_0j0
  · exact n5685_0_0j1
  · exact n5685_0_0j2
  · exact n5685_0_0j3
  · exact n5685_0_0j4
  · exact n5685_0_0j5
  · exact n5685_0_0j6
  · exact n5685_0_0j7
  · exact n5685_0_0j8
  · exact n5685_0_0j9
  · exact n5685_0_0j10
private theorem n5686_0_0j0 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t0
private theorem n5686_0_0j1 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t1
private theorem n5686_0_0j2 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t2
private theorem n5686_0_0j3 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t3
private theorem n5686_0_0j5 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t5
private theorem n5686_0_0j6 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5686_0_0v (fun _ => activeSpan129) n5686_0_0t6
private theorem n5686_0_0j7 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t7
private theorem n5686_0_0j8 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t8
private theorem n5686_0_0j9 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5686_0_0v (by simp) n5686_0_0t9
private theorem n5686_0_0j4 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5686_valid endpointValue5687_valid endpointPass5686_4
private theorem n5686_0_0j10 : SpanFeatureComponent (atomOwner ⟨5686,by decide⟩) 129 (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) (⟨349,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5686_valid endpointValue5687_valid endpointPass5686_10
theorem atomReplay5686 : Numerics.SpanFeatureBounds (atomOwner ⟨5686,by decide⟩) (atomSpan ⟨5686,by decide⟩) (atomLeft ⟨5686,by decide⟩) (atomRight ⟨5686,by decide⟩) := by
  have hs : atomSpan ⟨5686,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5686,by decide⟩ = (⟨1084290707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5686,by decide⟩ = (⟨349,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5686_0_0j0
  · exact n5686_0_0j1
  · exact n5686_0_0j2
  · exact n5686_0_0j3
  · exact n5686_0_0j4
  · exact n5686_0_0j5
  · exact n5686_0_0j6
  · exact n5686_0_0j7
  · exact n5686_0_0j8
  · exact n5686_0_0j9
  · exact n5686_0_0j10
private theorem n5687_0_0j0 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t0
private theorem n5687_0_0j1 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t1
private theorem n5687_0_0j2 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t2
private theorem n5687_0_0j3 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t3
private theorem n5687_0_0j5 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t5
private theorem n5687_0_0j6 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5687_0_0v (fun _ => activeSpan129) n5687_0_0t6
private theorem n5687_0_0j7 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t7
private theorem n5687_0_0j8 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t8
private theorem n5687_0_0j9 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5687_0_0v (by simp) n5687_0_0t9
private theorem n5687_0_0j4 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5687_valid endpointValue5688_valid endpointPass5687_4
private theorem n5687_0_0j10 : SpanFeatureComponent (atomOwner ⟨5687,by decide⟩) 129 (⟨349,540,by decide,by decide⟩ : ℚ) (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5687_valid endpointValue5688_valid endpointPass5687_10
theorem atomReplay5687 : Numerics.SpanFeatureBounds (atomOwner ⟨5687,by decide⟩) (atomSpan ⟨5687,by decide⟩) (atomLeft ⟨5687,by decide⟩) (atomRight ⟨5687,by decide⟩) := by
  have hs : atomSpan ⟨5687,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5687,by decide⟩ = (⟨349,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5687,by decide⟩ = (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5687_0_0j0
  · exact n5687_0_0j1
  · exact n5687_0_0j2
  · exact n5687_0_0j3
  · exact n5687_0_0j4
  · exact n5687_0_0j5
  · exact n5687_0_0j6
  · exact n5687_0_0j7
  · exact n5687_0_0j8
  · exact n5687_0_0j9
  · exact n5687_0_0j10
private theorem n5688_0_0j0 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t0
private theorem n5688_0_0j1 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t1
private theorem n5688_0_0j2 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t2
private theorem n5688_0_0j3 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t3
private theorem n5688_0_0j5 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t5
private theorem n5688_0_0j6 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5688_0_0v (fun _ => activeSpan129) n5688_0_0t6
private theorem n5688_0_0j7 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t7
private theorem n5688_0_0j8 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t8
private theorem n5688_0_0j9 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5688_0_0v (by simp) n5688_0_0t9
private theorem n5688_0_0j4 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5688_valid endpointValue5689_valid endpointPass5688_4
private theorem n5688_0_0j10 : SpanFeatureComponent (atomOwner ⟨5688,by decide⟩) 129 (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) (⟨27108361,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5688_valid endpointValue5689_valid endpointPass5688_10
theorem atomReplay5688 : Numerics.SpanFeatureBounds (atomOwner ⟨5688,by decide⟩) (atomSpan ⟨5688,by decide⟩) (atomLeft ⟨5688,by decide⟩) (atomRight ⟨5688,by decide⟩) := by
  have hs : atomSpan ⟨5688,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5688,by decide⟩ = (⟨29276635519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5688,by decide⟩ = (⟨27108361,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5688_0_0j0
  · exact n5688_0_0j1
  · exact n5688_0_0j2
  · exact n5688_0_0j3
  · exact n5688_0_0j4
  · exact n5688_0_0j5
  · exact n5688_0_0j6
  · exact n5688_0_0j7
  · exact n5688_0_0j8
  · exact n5688_0_0j9
  · exact n5688_0_0j10
private theorem n5689_0_0j0 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t0
private theorem n5689_0_0j1 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t1
private theorem n5689_0_0j2 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t2
private theorem n5689_0_0j3 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t3
private theorem n5689_0_0j5 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t5
private theorem n5689_0_0j6 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5689_0_0v (fun _ => activeSpan129) n5689_0_0t6
private theorem n5689_0_0j7 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t7
private theorem n5689_0_0j8 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t8
private theorem n5689_0_0j9 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5689_0_0v (by simp) n5689_0_0t9
private theorem n5689_0_0j4 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5689_valid endpointValue5690_valid endpointPass5689_4
private theorem n5689_0_0j10 : SpanFeatureComponent (atomOwner ⟨5689,by decide⟩) 129 (⟨27108361,41943040,by decide,by decide⟩ : ℚ) (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5689_valid endpointValue5690_valid endpointPass5689_10
theorem atomReplay5689 : Numerics.SpanFeatureBounds (atomOwner ⟨5689,by decide⟩) (atomSpan ⟨5689,by decide⟩) (atomLeft ⟨5689,by decide⟩) (atomRight ⟨5689,by decide⟩) := by
  have hs : atomSpan ⟨5689,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5689,by decide⟩ = (⟨27108361,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5689,by decide⟩ = (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5689_0_0j0
  · exact n5689_0_0j1
  · exact n5689_0_0j2
  · exact n5689_0_0j3
  · exact n5689_0_0j4
  · exact n5689_0_0j5
  · exact n5689_0_0j6
  · exact n5689_0_0j7
  · exact n5689_0_0j8
  · exact n5689_0_0j9
  · exact n5689_0_0j10
private theorem n5690_0_0j0 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t0
private theorem n5690_0_0j1 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t1
private theorem n5690_0_0j2 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t2
private theorem n5690_0_0j3 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t3
private theorem n5690_0_0j5 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t5
private theorem n5690_0_0j6 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5690_0_0v (fun _ => activeSpan129) n5690_0_0t6
private theorem n5690_0_0j7 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t7
private theorem n5690_0_0j8 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t8
private theorem n5690_0_0j9 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5690_0_0v (by simp) n5690_0_0t9
private theorem n5690_0_0j4 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5690_valid endpointValue5691_valid endpointPass5690_4
private theorem n5690_0_0j10 : SpanFeatureComponent (atomOwner ⟨5690,by decide⟩) 129 (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) (⟨457465951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5690_valid endpointValue5691_valid endpointPass5690_10
theorem atomReplay5690 : Numerics.SpanFeatureBounds (atomOwner ⟨5690,by decide⟩) (atomSpan ⟨5690,by decide⟩) (atomLeft ⟨5690,by decide⟩) (atomRight ⟨5690,by decide⟩) := by
  have hs : atomSpan ⟨5690,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5690,by decide⟩ = (⟨29277424997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5690,by decide⟩ = (⟨457465951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5690_0_0j0
  · exact n5690_0_0j1
  · exact n5690_0_0j2
  · exact n5690_0_0j3
  · exact n5690_0_0j4
  · exact n5690_0_0j5
  · exact n5690_0_0j6
  · exact n5690_0_0j7
  · exact n5690_0_0j8
  · exact n5690_0_0j9
  · exact n5690_0_0j10
private theorem n5691_0_0j0 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t0
private theorem n5691_0_0j1 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t1
private theorem n5691_0_0j2 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t2
private theorem n5691_0_0j3 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t3
private theorem n5691_0_0j5 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t5
private theorem n5691_0_0j6 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5691_0_0v (fun _ => activeSpan129) n5691_0_0t6
private theorem n5691_0_0j7 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t7
private theorem n5691_0_0j8 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t8
private theorem n5691_0_0j9 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5691_0_0v (by simp) n5691_0_0t9
private theorem n5691_0_0j4 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5691_valid endpointValue5692_valid endpointPass5691_4
private theorem n5691_0_0j10 : SpanFeatureComponent (atomOwner ⟨5691,by decide⟩) 129 (⟨457465951,707788800,by decide,by decide⟩ : ℚ) (⟨43375137,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5691_valid endpointValue5692_valid endpointPass5691_10
theorem atomReplay5691 : Numerics.SpanFeatureBounds (atomOwner ⟨5691,by decide⟩) (atomSpan ⟨5691,by decide⟩) (atomLeft ⟨5691,by decide⟩) (atomRight ⟨5691,by decide⟩) := by
  have hs : atomSpan ⟨5691,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5691,by decide⟩ = (⟨457465951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5691,by decide⟩ = (⟨43375137,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5691_0_0j0
  · exact n5691_0_0j1
  · exact n5691_0_0j2
  · exact n5691_0_0j3
  · exact n5691_0_0j4
  · exact n5691_0_0j5
  · exact n5691_0_0j6
  · exact n5691_0_0j7
  · exact n5691_0_0j8
  · exact n5691_0_0j9
  · exact n5691_0_0j10
private theorem n5692_0_0j0 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t0
private theorem n5692_0_0j1 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t1
private theorem n5692_0_0j2 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t2
private theorem n5692_0_0j3 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t3
private theorem n5692_0_0j5 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t5
private theorem n5692_0_0j6 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5692_0_0v (fun _ => activeSpan129) n5692_0_0t6
private theorem n5692_0_0j7 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t7
private theorem n5692_0_0j8 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t8
private theorem n5692_0_0j9 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5692_0_0v (by simp) n5692_0_0t9
private theorem n5692_0_0j4 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5692_valid endpointValue5693_valid endpointPass5692_4
private theorem n5692_0_0j10 : SpanFeatureComponent (atomOwner ⟨5692,by decide⟩) 129 (⟨43375137,67108864,by decide,by decide⟩ : ℚ) (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5692_valid endpointValue5693_valid endpointPass5692_10
theorem atomReplay5692 : Numerics.SpanFeatureBounds (atomOwner ⟨5692,by decide⟩) (atomSpan ⟨5692,by decide⟩) (atomLeft ⟨5692,by decide⟩) (atomRight ⟨5692,by decide⟩) := by
  have hs : atomSpan ⟨5692,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5692,by decide⟩ = (⟨43375137,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5692,by decide⟩ = (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5692_0_0j0
  · exact n5692_0_0j1
  · exact n5692_0_0j2
  · exact n5692_0_0j3
  · exact n5692_0_0j4
  · exact n5692_0_0j5
  · exact n5692_0_0j6
  · exact n5692_0_0j7
  · exact n5692_0_0j8
  · exact n5692_0_0j9
  · exact n5692_0_0j10
private theorem n5693_0_0j0 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t0
private theorem n5693_0_0j1 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t1
private theorem n5693_0_0j2 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t2
private theorem n5693_0_0j3 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t3
private theorem n5693_0_0j5 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t5
private theorem n5693_0_0j6 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5693_0_0v (fun _ => activeSpan129) n5693_0_0t6
private theorem n5693_0_0j7 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t7
private theorem n5693_0_0j8 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t8
private theorem n5693_0_0j9 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5693_0_0v (by simp) n5693_0_0t9
private theorem n5693_0_0j4 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5693_valid endpointValue5694_valid endpointPass5693_4
private theorem n5693_0_0j10 : SpanFeatureComponent (atomOwner ⟨5693,by decide⟩) 129 (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5693_valid endpointValue5694_valid endpointPass5693_10
theorem atomReplay5693 : Numerics.SpanFeatureBounds (atomOwner ⟨5693,by decide⟩) (atomSpan ⟨5693,by decide⟩) (atomLeft ⟨5693,by decide⟩) (atomRight ⟨5693,by decide⟩) := by
  have hs : atomSpan ⟨5693,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5693,by decide⟩ = (⟨3659826853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5693,by decide⟩ = (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5693_0_0j0
  · exact n5693_0_0j1
  · exact n5693_0_0j2
  · exact n5693_0_0j3
  · exact n5693_0_0j4
  · exact n5693_0_0j5
  · exact n5693_0_0j6
  · exact n5693_0_0j7
  · exact n5693_0_0j8
  · exact n5693_0_0j9
  · exact n5693_0_0j10
private theorem n5694_0_0j0 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t0
private theorem n5694_0_0j1 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t1
private theorem n5694_0_0j2 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t2
private theorem n5694_0_0j3 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t3
private theorem n5694_0_0j5 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t5
private theorem n5694_0_0j6 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5694_0_0v (fun _ => activeSpan129) n5694_0_0t6
private theorem n5694_0_0j7 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t7
private theorem n5694_0_0j8 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t8
private theorem n5694_0_0j9 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5694_0_0v (by simp) n5694_0_0t9
private theorem n5694_0_0j4 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5694_valid endpointValue5695_valid endpointPass5694_4
private theorem n5694_0_0j10 : SpanFeatureComponent (atomOwner ⟨5694,by decide⟩) 129 (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) (⟨2118013,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5694_valid endpointValue5695_valid endpointPass5694_10
theorem atomReplay5694 : Numerics.SpanFeatureBounds (atomOwner ⟨5694,by decide⟩) (atomSpan ⟨5694,by decide⟩) (atomLeft ⟨5694,by decide⟩) (atomRight ⟨5694,by decide⟩) := by
  have hs : atomSpan ⟨5694,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5694,by decide⟩ = (⟨5855802581,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5694,by decide⟩ = (⟨2118013,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5694_0_0j0
  · exact n5694_0_0j1
  · exact n5694_0_0j2
  · exact n5694_0_0j3
  · exact n5694_0_0j4
  · exact n5694_0_0j5
  · exact n5694_0_0j6
  · exact n5694_0_0j7
  · exact n5694_0_0j8
  · exact n5694_0_0j9
  · exact n5694_0_0j10
private theorem n5695_0_0j0 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t0
private theorem n5695_0_0j1 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t1
private theorem n5695_0_0j2 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t2
private theorem n5695_0_0j3 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t3
private theorem n5695_0_0j5 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t5
private theorem n5695_0_0j6 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5695_0_0v (fun _ => activeSpan129) n5695_0_0t6
private theorem n5695_0_0j7 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t7
private theorem n5695_0_0j8 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t8
private theorem n5695_0_0j9 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5695_0_0v (by simp) n5695_0_0t9
private theorem n5695_0_0j4 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5695_valid endpointValue5696_valid endpointPass5695_4
private theorem n5695_0_0j10 : SpanFeatureComponent (atomOwner ⟨5695,by decide⟩) 129 (⟨2118013,3276800,by decide,by decide⟩ : ℚ) (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5695_valid endpointValue5696_valid endpointPass5695_10
theorem atomReplay5695 : Numerics.SpanFeatureBounds (atomOwner ⟨5695,by decide⟩) (atomSpan ⟨5695,by decide⟩) (atomLeft ⟨5695,by decide⟩) (atomRight ⟨5695,by decide⟩) := by
  have hs : atomSpan ⟨5695,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5695,by decide⟩ = (⟨2118013,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5695,by decide⟩ = (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5695_0_0j0
  · exact n5695_0_0j1
  · exact n5695_0_0j2
  · exact n5695_0_0j3
  · exact n5695_0_0j4
  · exact n5695_0_0j5
  · exact n5695_0_0j6
  · exact n5695_0_0j7
  · exact n5695_0_0j8
  · exact n5695_0_0j9
  · exact n5695_0_0j10

theorem replayPart177 : CoversIndices AtomReplayed 5664 5696 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5664 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5664
  · intro h
    exact atomReplay5665
  · intro h
    exact atomReplay5666
  · intro h
    exact atomReplay5667
  · intro h
    exact atomReplay5668
  · intro h
    exact atomReplay5669
  · intro h
    exact atomReplay5670
  · intro h
    exact atomReplay5671
  · intro h
    exact atomReplay5672
  · intro h
    exact atomReplay5673
  · intro h
    exact atomReplay5674
  · intro h
    exact atomReplay5675
  · intro h
    exact atomReplay5676
  · intro h
    exact atomReplay5677
  · intro h
    exact atomReplay5678
  · intro h
    exact atomReplay5679
  · intro h
    exact atomReplay5680
  · intro h
    exact atomReplay5681
  · intro h
    exact atomReplay5682
  · intro h
    exact atomReplay5683
  · intro h
    exact atomReplay5684
  · intro h
    exact atomReplay5685
  · intro h
    exact atomReplay5686
  · intro h
    exact atomReplay5687
  · intro h
    exact atomReplay5688
  · intro h
    exact atomReplay5689
  · intro h
    exact atomReplay5690
  · intro h
    exact atomReplay5691
  · intro h
    exact atomReplay5692
  · intro h
    exact atomReplay5693
  · intro h
    exact atomReplay5694
  · intro h
    exact atomReplay5695
end Frankl.CertificateFeature
