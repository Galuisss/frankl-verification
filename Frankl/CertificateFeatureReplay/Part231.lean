import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part231
import Frankl.CertificateFeatureReplay.Part229
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7392_0_0j0 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t0
private theorem n7392_0_0j1 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t1
private theorem n7392_0_0j2 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t2
private theorem n7392_0_0j3 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t3
private theorem n7392_0_0j5 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t5
private theorem n7392_0_0j6 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7392_0_0v (fun _ => activeSpan132) n7392_0_0t6
private theorem n7392_0_0j7 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t7
private theorem n7392_0_0j8 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t8
private theorem n7392_0_0j9 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7392_0_0v (by simp) n7392_0_0t9
private theorem n7392_0_0j4 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7392_valid endpointValue7393_valid endpointPass7392_4
private theorem n7392_0_0j10 : SpanFeatureComponent (atomOwner ⟨7392,by decide⟩) 132 (⟨17302341,26214400,by decide,by decide⟩ : ℚ) (⟨58396051,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7392_valid endpointValue7393_valid endpointPass7392_10
theorem atomReplay7392 : Numerics.SpanFeatureBounds (atomOwner ⟨7392,by decide⟩) (atomSpan ⟨7392,by decide⟩) (atomLeft ⟨7392,by decide⟩) (atomRight ⟨7392,by decide⟩) := by
  have hs : atomSpan ⟨7392,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7392,by decide⟩ = (⟨17302341,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7392,by decide⟩ = (⟨58396051,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7392_0_0j0
  · exact n7392_0_0j1
  · exact n7392_0_0j2
  · exact n7392_0_0j3
  · exact n7392_0_0j4
  · exact n7392_0_0j5
  · exact n7392_0_0j6
  · exact n7392_0_0j7
  · exact n7392_0_0j8
  · exact n7392_0_0j9
  · exact n7392_0_0j10
private theorem n7393_0_0j0 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t0
private theorem n7393_0_0j1 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t1
private theorem n7393_0_0j2 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t2
private theorem n7393_0_0j3 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t3
private theorem n7393_0_0j5 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t5
private theorem n7393_0_0j6 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7393_0_0v (fun _ => activeSpan132) n7393_0_0t6
private theorem n7393_0_0j7 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t7
private theorem n7393_0_0j8 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t8
private theorem n7393_0_0j9 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7393_0_0v (by simp) n7393_0_0t9
private theorem n7393_0_0j4 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7393_valid endpointValue7394_valid endpointPass7393_4
private theorem n7393_0_0j10 : SpanFeatureComponent (atomOwner ⟨7393,by decide⟩) 132 (⟨58396051,88473600,by decide,by decide⟩ : ℚ) (⟨18686965,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7393_valid endpointValue7394_valid endpointPass7393_10
theorem atomReplay7393 : Numerics.SpanFeatureBounds (atomOwner ⟨7393,by decide⟩) (atomSpan ⟨7393,by decide⟩) (atomLeft ⟨7393,by decide⟩) (atomRight ⟨7393,by decide⟩) := by
  have hs : atomSpan ⟨7393,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7393,by decide⟩ = (⟨58396051,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7393,by decide⟩ = (⟨18686965,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7393_0_0j0
  · exact n7393_0_0j1
  · exact n7393_0_0j2
  · exact n7393_0_0j3
  · exact n7393_0_0j4
  · exact n7393_0_0j5
  · exact n7393_0_0j6
  · exact n7393_0_0j7
  · exact n7393_0_0j8
  · exact n7393_0_0j9
  · exact n7393_0_0j10
private theorem n7394_0_0j0 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t0
private theorem n7394_0_0j1 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t1
private theorem n7394_0_0j2 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t2
private theorem n7394_0_0j3 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t3
private theorem n7394_0_0j5 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t5
private theorem n7394_0_0j6 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7394_0_0v (fun _ => activeSpan132) n7394_0_0t6
private theorem n7394_0_0j7 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t7
private theorem n7394_0_0j8 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t8
private theorem n7394_0_0j9 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7394_0_0v (by simp) n7394_0_0t9
private theorem n7394_0_0j4 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7394_valid endpointValue7395_valid endpointPass7394_4
private theorem n7394_0_0j10 : SpanFeatureComponent (atomOwner ⟨7394,by decide⟩) 132 (⟨18686965,28311552,by decide,by decide⟩ : ℚ) (⟨270359,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7394_valid endpointValue7395_valid endpointPass7394_10
theorem atomReplay7394 : Numerics.SpanFeatureBounds (atomOwner ⟨7394,by decide⟩) (atomSpan ⟨7394,by decide⟩) (atomLeft ⟨7394,by decide⟩) (atomRight ⟨7394,by decide⟩) := by
  have hs : atomSpan ⟨7394,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7394,by decide⟩ = (⟨18686965,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7394,by decide⟩ = (⟨270359,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7394_0_0j0
  · exact n7394_0_0j1
  · exact n7394_0_0j2
  · exact n7394_0_0j3
  · exact n7394_0_0j4
  · exact n7394_0_0j5
  · exact n7394_0_0j6
  · exact n7394_0_0j7
  · exact n7394_0_0j8
  · exact n7394_0_0j9
  · exact n7394_0_0j10
private theorem n7395_0_0j0 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t0
private theorem n7395_0_0j1 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t1
private theorem n7395_0_0j2 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t2
private theorem n7395_0_0j3 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t3
private theorem n7395_0_0j5 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t5
private theorem n7395_0_0j6 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7395_0_0v (fun _ => activeSpan132) n7395_0_0t6
private theorem n7395_0_0j7 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t7
private theorem n7395_0_0j8 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t8
private theorem n7395_0_0j9 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7395_0_0v (by simp) n7395_0_0t9
private theorem n7395_0_0j4 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7395_valid endpointValue7396_valid endpointPass7395_4
private theorem n7395_0_0j10 : SpanFeatureComponent (atomOwner ⟨7395,by decide⟩) 132 (⟨270359,409600,by decide,by decide⟩ : ℚ) (⟨467187083,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7395_valid endpointValue7396_valid endpointPass7395_10
theorem atomReplay7395 : Numerics.SpanFeatureBounds (atomOwner ⟨7395,by decide⟩) (atomSpan ⟨7395,by decide⟩) (atomLeft ⟨7395,by decide⟩) (atomRight ⟨7395,by decide⟩) := by
  have hs : atomSpan ⟨7395,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7395,by decide⟩ = (⟨270359,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7395,by decide⟩ = (⟨467187083,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7395_0_0j0
  · exact n7395_0_0j1
  · exact n7395_0_0j2
  · exact n7395_0_0j3
  · exact n7395_0_0j4
  · exact n7395_0_0j5
  · exact n7395_0_0j6
  · exact n7395_0_0j7
  · exact n7395_0_0j8
  · exact n7395_0_0j9
  · exact n7395_0_0j10
private theorem n7396_0_0j0 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t0
private theorem n7396_0_0j1 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t1
private theorem n7396_0_0j2 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t2
private theorem n7396_0_0j3 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t3
private theorem n7396_0_0j5 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t5
private theorem n7396_0_0j6 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7396_0_0v (fun _ => activeSpan132) n7396_0_0t6
private theorem n7396_0_0j7 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t7
private theorem n7396_0_0j8 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t8
private theorem n7396_0_0j9 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7396_0_0v (by simp) n7396_0_0t9
private theorem n7396_0_0j4 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7396_valid endpointValue7397_valid endpointPass7396_4
private theorem n7396_0_0j10 : SpanFeatureComponent (atomOwner ⟨7396,by decide⟩) 132 (⟨467187083,707788800,by decide,by decide⟩ : ℚ) (⟨58399289,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7396_valid endpointValue7397_valid endpointPass7396_10
theorem atomReplay7396 : Numerics.SpanFeatureBounds (atomOwner ⟨7396,by decide⟩) (atomSpan ⟨7396,by decide⟩) (atomLeft ⟨7396,by decide⟩) (atomRight ⟨7396,by decide⟩) := by
  have hs : atomSpan ⟨7396,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7396,by decide⟩ = (⟨467187083,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7396,by decide⟩ = (⟨58399289,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7396_0_0j0
  · exact n7396_0_0j1
  · exact n7396_0_0j2
  · exact n7396_0_0j3
  · exact n7396_0_0j4
  · exact n7396_0_0j5
  · exact n7396_0_0j6
  · exact n7396_0_0j7
  · exact n7396_0_0j8
  · exact n7396_0_0j9
  · exact n7396_0_0j10
private theorem n7397_0_0j0 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t0
private theorem n7397_0_0j1 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t1
private theorem n7397_0_0j2 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t2
private theorem n7397_0_0j3 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t3
private theorem n7397_0_0j5 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t5
private theorem n7397_0_0j6 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7397_0_0v (fun _ => activeSpan132) n7397_0_0t6
private theorem n7397_0_0j7 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t7
private theorem n7397_0_0j8 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t8
private theorem n7397_0_0j9 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7397_0_0v (by simp) n7397_0_0t9
private theorem n7397_0_0j4 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7397_valid endpointValue7398_valid endpointPass7397_4
private theorem n7397_0_0j10 : SpanFeatureComponent (atomOwner ⟨7397,by decide⟩) 132 (⟨58399289,88473600,by decide,by decide⟩ : ℚ) (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7397_valid endpointValue7398_valid endpointPass7397_10
theorem atomReplay7397 : Numerics.SpanFeatureBounds (atomOwner ⟨7397,by decide⟩) (atomSpan ⟨7397,by decide⟩) (atomLeft ⟨7397,by decide⟩) (atomRight ⟨7397,by decide⟩) := by
  have hs : atomSpan ⟨7397,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7397,by decide⟩ = (⟨58399289,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7397,by decide⟩ = (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7397_0_0j0
  · exact n7397_0_0j1
  · exact n7397_0_0j2
  · exact n7397_0_0j3
  · exact n7397_0_0j4
  · exact n7397_0_0j5
  · exact n7397_0_0j6
  · exact n7397_0_0j7
  · exact n7397_0_0j8
  · exact n7397_0_0j9
  · exact n7397_0_0j10
private theorem n7398_0_0j0 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t0
private theorem n7398_0_0j1 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t1
private theorem n7398_0_0j2 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t2
private theorem n7398_0_0j3 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t3
private theorem n7398_0_0j5 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t5
private theorem n7398_0_0j6 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7398_0_0v (fun _ => activeSpan132) n7398_0_0t6
private theorem n7398_0_0j7 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t7
private theorem n7398_0_0j8 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t8
private theorem n7398_0_0j9 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7398_0_0v (by simp) n7398_0_0t9
private theorem n7398_0_0j4 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7398_valid endpointValue7399_valid endpointPass7398_4
private theorem n7398_0_0j10 : SpanFeatureComponent (atomOwner ⟨7398,by decide⟩) 132 (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) (⟨17303779,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7398_valid endpointValue7399_valid endpointPass7398_10
theorem atomReplay7398 : Numerics.SpanFeatureBounds (atomOwner ⟨7398,by decide⟩) (atomSpan ⟨7398,by decide⟩) (atomLeft ⟨7398,by decide⟩) (atomRight ⟨7398,by decide⟩) := by
  have hs : atomSpan ⟨7398,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7398,by decide⟩ = (⟨3737584891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7398,by decide⟩ = (⟨17303779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7398_0_0j0
  · exact n7398_0_0j1
  · exact n7398_0_0j2
  · exact n7398_0_0j3
  · exact n7398_0_0j4
  · exact n7398_0_0j5
  · exact n7398_0_0j6
  · exact n7398_0_0j7
  · exact n7398_0_0j8
  · exact n7398_0_0j9
  · exact n7398_0_0j10
private theorem n7399_0_0j0 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t0
private theorem n7399_0_0j1 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t1
private theorem n7399_0_0j2 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t2
private theorem n7399_0_0j3 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t3
private theorem n7399_0_0j5 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t5
private theorem n7399_0_0j6 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7399_0_0v (fun _ => activeSpan132) n7399_0_0t6
private theorem n7399_0_0j7 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t7
private theorem n7399_0_0j8 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t8
private theorem n7399_0_0j9 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7399_0_0v (by simp) n7399_0_0t9
private theorem n7399_0_0j4 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7399_valid endpointValue7400_valid endpointPass7399_4
private theorem n7399_0_0j10 : SpanFeatureComponent (atomOwner ⟨7399,by decide⟩) 132 (⟨17303779,26214400,by decide,by decide⟩ : ℚ) (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7399_valid endpointValue7400_valid endpointPass7399_10
theorem atomReplay7399 : Numerics.SpanFeatureBounds (atomOwner ⟨7399,by decide⟩) (atomSpan ⟨7399,by decide⟩) (atomLeft ⟨7399,by decide⟩) (atomRight ⟨7399,by decide⟩) := by
  have hs : atomSpan ⟨7399,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7399,by decide⟩ = (⟨17303779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7399,by decide⟩ = (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7399_0_0j0
  · exact n7399_0_0j1
  · exact n7399_0_0j2
  · exact n7399_0_0j3
  · exact n7399_0_0j4
  · exact n7399_0_0j5
  · exact n7399_0_0j6
  · exact n7399_0_0j7
  · exact n7399_0_0j8
  · exact n7399_0_0j9
  · exact n7399_0_0j10
private theorem n7400_0_0j0 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t0
private theorem n7400_0_0j1 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t1
private theorem n7400_0_0j2 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t2
private theorem n7400_0_0j3 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t3
private theorem n7400_0_0j5 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t5
private theorem n7400_0_0j6 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7400_0_0v (fun _ => activeSpan132) n7400_0_0t6
private theorem n7400_0_0j7 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t7
private theorem n7400_0_0j8 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t8
private theorem n7400_0_0j9 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7400_0_0v (by simp) n7400_0_0t9
private theorem n7400_0_0j4 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7400_valid endpointValue7401_valid endpointPass7400_4
private theorem n7400_0_0j10 : SpanFeatureComponent (atomOwner ⟨7400,by decide⟩) 132 (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) (⟨22813,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7400_valid endpointValue7401_valid endpointPass7400_10
theorem atomReplay7400 : Numerics.SpanFeatureBounds (atomOwner ⟨7400,by decide⟩) (atomSpan ⟨7400,by decide⟩) (atomLeft ⟨7400,by decide⟩) (atomRight ⟨7400,by decide⟩) := by
  have hs : atomSpan ⟨7400,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7400,by decide⟩ = (⟨3737648609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7400,by decide⟩ = (⟨22813,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7400_0_0j0
  · exact n7400_0_0j1
  · exact n7400_0_0j2
  · exact n7400_0_0j3
  · exact n7400_0_0j4
  · exact n7400_0_0j5
  · exact n7400_0_0j6
  · exact n7400_0_0j7
  · exact n7400_0_0j8
  · exact n7400_0_0j9
  · exact n7400_0_0j10
private theorem n7401_0_0j0 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t0
private theorem n7401_0_0j1 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t1
private theorem n7401_0_0j2 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t2
private theorem n7401_0_0j3 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t3
private theorem n7401_0_0j5 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t5
private theorem n7401_0_0j6 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7401_0_0v (fun _ => activeSpan132) n7401_0_0t6
private theorem n7401_0_0j7 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t7
private theorem n7401_0_0j8 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t8
private theorem n7401_0_0j9 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7401_0_0v (by simp) n7401_0_0t9
private theorem n7401_0_0j4 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7401_valid endpointValue7402_valid endpointPass7401_4
private theorem n7401_0_0j10 : SpanFeatureComponent (atomOwner ⟨7401,by decide⟩) 132 (⟨22813,34560,by decide,by decide⟩ : ℚ) (⟨138433933,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7401_valid endpointValue7402_valid endpointPass7401_10
theorem atomReplay7401 : Numerics.SpanFeatureBounds (atomOwner ⟨7401,by decide⟩) (atomSpan ⟨7401,by decide⟩) (atomLeft ⟨7401,by decide⟩) (atomRight ⟨7401,by decide⟩) := by
  have hs : atomSpan ⟨7401,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7401,by decide⟩ = (⟨22813,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7401,by decide⟩ = (⟨138433933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7401_0_0j0
  · exact n7401_0_0j1
  · exact n7401_0_0j2
  · exact n7401_0_0j3
  · exact n7401_0_0j4
  · exact n7401_0_0j5
  · exact n7401_0_0j6
  · exact n7401_0_0j7
  · exact n7401_0_0j8
  · exact n7401_0_0j9
  · exact n7401_0_0j10
private theorem n7402_0_0j0 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t0
private theorem n7402_0_0j1 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t1
private theorem n7402_0_0j2 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t2
private theorem n7402_0_0j3 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t3
private theorem n7402_0_0j5 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t5
private theorem n7402_0_0j6 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7402_0_0v (fun _ => activeSpan132) n7402_0_0t6
private theorem n7402_0_0j7 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t7
private theorem n7402_0_0j8 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t8
private theorem n7402_0_0j9 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7402_0_0v (by simp) n7402_0_0t9
private theorem n7402_0_0j4 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7402_valid endpointValue7403_valid endpointPass7402_4
private theorem n7402_0_0j10 : SpanFeatureComponent (atomOwner ⟨7402,by decide⟩) 132 (⟨138433933,209715200,by decide,by decide⟩ : ℚ) (⟨467218927,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7402_valid endpointValue7403_valid endpointPass7402_10
theorem atomReplay7402 : Numerics.SpanFeatureBounds (atomOwner ⟨7402,by decide⟩) (atomSpan ⟨7402,by decide⟩) (atomLeft ⟨7402,by decide⟩) (atomRight ⟨7402,by decide⟩) := by
  have hs : atomSpan ⟨7402,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7402,by decide⟩ = (⟨138433933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7402,by decide⟩ = (⟨467218927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7402_0_0j0
  · exact n7402_0_0j1
  · exact n7402_0_0j2
  · exact n7402_0_0j3
  · exact n7402_0_0j4
  · exact n7402_0_0j5
  · exact n7402_0_0j6
  · exact n7402_0_0j7
  · exact n7402_0_0j8
  · exact n7402_0_0j9
  · exact n7402_0_0j10
private theorem n7403_0_0j0 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t0
private theorem n7403_0_0j1 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t1
private theorem n7403_0_0j2 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t2
private theorem n7403_0_0j3 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t3
private theorem n7403_0_0j5 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t5
private theorem n7403_0_0j6 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7403_0_0v (fun _ => activeSpan132) n7403_0_0t6
private theorem n7403_0_0j7 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t7
private theorem n7403_0_0j8 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t8
private theorem n7403_0_0j9 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7403_0_0v (by simp) n7403_0_0t9
private theorem n7403_0_0j4 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7403_valid endpointValue7404_valid endpointPass7403_4
private theorem n7403_0_0j10 : SpanFeatureComponent (atomOwner ⟨7403,by decide⟩) 132 (⟨467218927,707788800,by decide,by decide⟩ : ℚ) (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7403_valid endpointValue7404_valid endpointPass7403_10
theorem atomReplay7403 : Numerics.SpanFeatureBounds (atomOwner ⟨7403,by decide⟩) (atomSpan ⟨7403,by decide⟩) (atomLeft ⟨7403,by decide⟩) (atomRight ⟨7403,by decide⟩) := by
  have hs : atomSpan ⟨7403,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7403,by decide⟩ = (⟨467218927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7403,by decide⟩ = (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7403_0_0j0
  · exact n7403_0_0j1
  · exact n7403_0_0j2
  · exact n7403_0_0j3
  · exact n7403_0_0j4
  · exact n7403_0_0j5
  · exact n7403_0_0j6
  · exact n7403_0_0j7
  · exact n7403_0_0j8
  · exact n7403_0_0j9
  · exact n7403_0_0j10
private theorem n7404_0_0j0 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t0
private theorem n7404_0_0j1 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t1
private theorem n7404_0_0j2 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t2
private theorem n7404_0_0j3 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t3
private theorem n7404_0_0j5 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t5
private theorem n7404_0_0j6 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7404_0_0v (fun _ => activeSpan132) n7404_0_0t6
private theorem n7404_0_0j7 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t7
private theorem n7404_0_0j8 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t8
private theorem n7404_0_0j9 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7404_0_0v (by simp) n7404_0_0t9
private theorem n7404_0_0j4 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7404_valid endpointValue7405_valid endpointPass7404_4
private theorem n7404_0_0j10 : SpanFeatureComponent (atomOwner ⟨7404,by decide⟩) 132 (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) (⟨2163093,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7404_valid endpointValue7405_valid endpointPass7404_10
theorem atomReplay7404 : Numerics.SpanFeatureBounds (atomOwner ⟨7404,by decide⟩) (atomSpan ⟨7404,by decide⟩) (atomLeft ⟨7404,by decide⟩) (atomRight ⟨7404,by decide⟩) := by
  have hs : atomSpan ⟨7404,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7404,by decide⟩ = (⟨3737787589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7404,by decide⟩ = (⟨2163093,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7404_0_0j0
  · exact n7404_0_0j1
  · exact n7404_0_0j2
  · exact n7404_0_0j3
  · exact n7404_0_0j4
  · exact n7404_0_0j5
  · exact n7404_0_0j6
  · exact n7404_0_0j7
  · exact n7404_0_0j8
  · exact n7404_0_0j9
  · exact n7404_0_0j10
private theorem n7405_0_0j0 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t0
private theorem n7405_0_0j1 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t1
private theorem n7405_0_0j2 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t2
private theorem n7405_0_0j3 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t3
private theorem n7405_0_0j5 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t5
private theorem n7405_0_0j6 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7405_0_0v (fun _ => activeSpan132) n7405_0_0t6
private theorem n7405_0_0j7 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t7
private theorem n7405_0_0j8 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t8
private theorem n7405_0_0j9 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7405_0_0v (by simp) n7405_0_0t9
private theorem n7405_0_0j4 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7405_valid endpointValue7406_valid endpointPass7405_4
private theorem n7405_0_0j10 : SpanFeatureComponent (atomOwner ⟨7405,by decide⟩) 132 (⟨2163093,3276800,by decide,by decide⟩ : ℚ) (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7405_valid endpointValue7406_valid endpointPass7405_10
theorem atomReplay7405 : Numerics.SpanFeatureBounds (atomOwner ⟨7405,by decide⟩) (atomSpan ⟨7405,by decide⟩) (atomLeft ⟨7405,by decide⟩) (atomRight ⟨7405,by decide⟩) := by
  have hs : atomSpan ⟨7405,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7405,by decide⟩ = (⟨2163093,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7405,by decide⟩ = (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7405_0_0j0
  · exact n7405_0_0j1
  · exact n7405_0_0j2
  · exact n7405_0_0j3
  · exact n7405_0_0j4
  · exact n7405_0_0j5
  · exact n7405_0_0j6
  · exact n7405_0_0j7
  · exact n7405_0_0j8
  · exact n7405_0_0j9
  · exact n7405_0_0j10
private theorem n7406_0_0j0 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t0
private theorem n7406_0_0j1 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t1
private theorem n7406_0_0j2 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t2
private theorem n7406_0_0j3 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t3
private theorem n7406_0_0j5 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t5
private theorem n7406_0_0j6 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7406_0_0v (fun _ => activeSpan132) n7406_0_0t6
private theorem n7406_0_0j7 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t7
private theorem n7406_0_0j8 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t8
private theorem n7406_0_0j9 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7406_0_0v (by simp) n7406_0_0t9
private theorem n7406_0_0j4 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7406_valid endpointValue7407_valid endpointPass7406_4
private theorem n7406_0_0j10 : SpanFeatureComponent (atomOwner ⟨7406,by decide⟩) 132 (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) (⟨467237717,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7406_valid endpointValue7407_valid endpointPass7406_10
theorem atomReplay7406 : Numerics.SpanFeatureBounds (atomOwner ⟨7406,by decide⟩) (atomSpan ⟨7406,by decide⟩) (atomLeft ⟨7406,by decide⟩) (atomRight ⟨7406,by decide⟩) := by
  have hs : atomSpan ⟨7406,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7406,by decide⟩ = (⟨747572551,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7406,by decide⟩ = (⟨467237717,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7406_0_0j0
  · exact n7406_0_0j1
  · exact n7406_0_0j2
  · exact n7406_0_0j3
  · exact n7406_0_0j4
  · exact n7406_0_0j5
  · exact n7406_0_0j6
  · exact n7406_0_0j7
  · exact n7406_0_0j8
  · exact n7406_0_0j9
  · exact n7406_0_0j10
private theorem n7407_0_0j0 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t0
private theorem n7407_0_0j1 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t1
private theorem n7407_0_0j2 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t2
private theorem n7407_0_0j3 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t3
private theorem n7407_0_0j5 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t5
private theorem n7407_0_0j6 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7407_0_0v (fun _ => activeSpan132) n7407_0_0t6
private theorem n7407_0_0j7 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t7
private theorem n7407_0_0j8 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t8
private theorem n7407_0_0j9 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7407_0_0v (by simp) n7407_0_0t9
private theorem n7407_0_0j4 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7407_valid endpointValue7408_valid endpointPass7407_4
private theorem n7407_0_0j10 : SpanFeatureComponent (atomOwner ⟨7407,by decide⟩) 132 (⟨467237717,707788800,by decide,by decide⟩ : ℚ) (⟨138442283,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7407_valid endpointValue7408_valid endpointPass7407_10
theorem atomReplay7407 : Numerics.SpanFeatureBounds (atomOwner ⟨7407,by decide⟩) (atomSpan ⟨7407,by decide⟩) (atomLeft ⟨7407,by decide⟩) (atomRight ⟨7407,by decide⟩) := by
  have hs : atomSpan ⟨7407,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7407,by decide⟩ = (⟨467237717,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7407,by decide⟩ = (⟨138442283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7407_0_0j0
  · exact n7407_0_0j1
  · exact n7407_0_0j2
  · exact n7407_0_0j3
  · exact n7407_0_0j4
  · exact n7407_0_0j5
  · exact n7407_0_0j6
  · exact n7407_0_0j7
  · exact n7407_0_0j8
  · exact n7407_0_0j9
  · exact n7407_0_0j10
private theorem n7408_0_0j0 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t0
private theorem n7408_0_0j1 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t1
private theorem n7408_0_0j2 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t2
private theorem n7408_0_0j3 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t3
private theorem n7408_0_0j5 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t5
private theorem n7408_0_0j6 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7408_0_0v (fun _ => activeSpan132) n7408_0_0t6
private theorem n7408_0_0j7 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t7
private theorem n7408_0_0j8 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t8
private theorem n7408_0_0j9 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7408_0_0v (by simp) n7408_0_0t9
private theorem n7408_0_0j4 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7408_valid endpointValue7409_valid endpointPass7408_4
private theorem n7408_0_0j10 : SpanFeatureComponent (atomOwner ⟨7408,by decide⟩) 132 (⟨138442283,209715200,by decide,by decide⟩ : ℚ) (⟨7300747,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7408_valid endpointValue7409_valid endpointPass7408_10
theorem atomReplay7408 : Numerics.SpanFeatureBounds (atomOwner ⟨7408,by decide⟩) (atomSpan ⟨7408,by decide⟩) (atomLeft ⟨7408,by decide⟩) (atomRight ⟨7408,by decide⟩) := by
  have hs : atomSpan ⟨7408,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7408,by decide⟩ = (⟨138442283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7408,by decide⟩ = (⟨7300747,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7408_0_0j0
  · exact n7408_0_0j1
  · exact n7408_0_0j2
  · exact n7408_0_0j3
  · exact n7408_0_0j4
  · exact n7408_0_0j5
  · exact n7408_0_0j6
  · exact n7408_0_0j7
  · exact n7408_0_0j8
  · exact n7408_0_0j9
  · exact n7408_0_0j10
private theorem n7409_0_0j0 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t0
private theorem n7409_0_0j1 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t1
private theorem n7409_0_0j2 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t2
private theorem n7409_0_0j3 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t3
private theorem n7409_0_0j5 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t5
private theorem n7409_0_0j6 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7409_0_0v (fun _ => activeSpan132) n7409_0_0t6
private theorem n7409_0_0j7 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t7
private theorem n7409_0_0j8 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t8
private theorem n7409_0_0j9 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7409_0_0v (by simp) n7409_0_0t9
private theorem n7409_0_0j4 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7409_valid endpointValue7410_valid endpointPass7409_4
private theorem n7409_0_0j10 : SpanFeatureComponent (atomOwner ⟨7409,by decide⟩) 132 (⟨7300747,11059200,by decide,by decide⟩ : ℚ) (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7409_valid endpointValue7410_valid endpointPass7409_10
theorem atomReplay7409 : Numerics.SpanFeatureBounds (atomOwner ⟨7409,by decide⟩) (atomSpan ⟨7409,by decide⟩) (atomLeft ⟨7409,by decide⟩) (atomRight ⟨7409,by decide⟩) := by
  have hs : atomSpan ⟨7409,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7409,by decide⟩ = (⟨7300747,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7409,by decide⟩ = (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7409_0_0j0
  · exact n7409_0_0j1
  · exact n7409_0_0j2
  · exact n7409_0_0j3
  · exact n7409_0_0j4
  · exact n7409_0_0j5
  · exact n7409_0_0j6
  · exact n7409_0_0j7
  · exact n7409_0_0j8
  · exact n7409_0_0j9
  · exact n7409_0_0j10
private theorem n7410_0_0j0 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t0
private theorem n7410_0_0j1 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t1
private theorem n7410_0_0j2 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t2
private theorem n7410_0_0j3 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t3
private theorem n7410_0_0j5 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t5
private theorem n7410_0_0j6 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7410_0_0v (fun _ => activeSpan132) n7410_0_0t6
private theorem n7410_0_0j7 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t7
private theorem n7410_0_0j8 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t8
private theorem n7410_0_0j9 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7410_0_0v (by simp) n7410_0_0t9
private theorem n7410_0_0j4 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7410_valid endpointValue7411_valid endpointPass7410_4
private theorem n7410_0_0j10 : SpanFeatureComponent (atomOwner ⟨7410,by decide⟩) 132 (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) (⟨3461173,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7410_valid endpointValue7411_valid endpointPass7410_10
theorem atomReplay7410 : Numerics.SpanFeatureBounds (atomOwner ⟨7410,by decide⟩) (atomSpan ⟨7410,by decide⟩) (atomLeft ⟨7410,by decide⟩) (atomRight ⟨7410,by decide⟩) := by
  have hs : atomSpan ⟨7410,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7410,by decide⟩ = (⟨3738024199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7410,by decide⟩ = (⟨3461173,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7410_0_0j0
  · exact n7410_0_0j1
  · exact n7410_0_0j2
  · exact n7410_0_0j3
  · exact n7410_0_0j4
  · exact n7410_0_0j5
  · exact n7410_0_0j6
  · exact n7410_0_0j7
  · exact n7410_0_0j8
  · exact n7410_0_0j9
  · exact n7410_0_0j10
private theorem n7411_0_0j0 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t0
private theorem n7411_0_0j1 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t1
private theorem n7411_0_0j2 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t2
private theorem n7411_0_0j3 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t3
private theorem n7411_0_0j5 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t5
private theorem n7411_0_0j6 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7411_0_0v (fun _ => activeSpan132) n7411_0_0t6
private theorem n7411_0_0j7 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t7
private theorem n7411_0_0j8 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t8
private theorem n7411_0_0j9 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7411_0_0v (by simp) n7411_0_0t9
private theorem n7411_0_0j4 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7411_valid endpointValue7412_valid endpointPass7411_4
private theorem n7411_0_0j10 : SpanFeatureComponent (atomOwner ⟨7411,by decide⟩) 132 (⟨3461173,5242880,by decide,by decide⟩ : ℚ) (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7411_valid endpointValue7412_valid endpointPass7411_10
theorem atomReplay7411 : Numerics.SpanFeatureBounds (atomOwner ⟨7411,by decide⟩) (atomSpan ⟨7411,by decide⟩) (atomLeft ⟨7411,by decide⟩) (atomRight ⟨7411,by decide⟩) := by
  have hs : atomSpan ⟨7411,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7411,by decide⟩ = (⟨3461173,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7411,by decide⟩ = (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7411_0_0j0
  · exact n7411_0_0j1
  · exact n7411_0_0j2
  · exact n7411_0_0j3
  · exact n7411_0_0j4
  · exact n7411_0_0j5
  · exact n7411_0_0j6
  · exact n7411_0_0j7
  · exact n7411_0_0j8
  · exact n7411_0_0j9
  · exact n7411_0_0j10
private theorem n7412_0_0j0 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t0
private theorem n7412_0_0j1 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t1
private theorem n7412_0_0j2 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t2
private theorem n7412_0_0j3 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t3
private theorem n7412_0_0j5 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t5
private theorem n7412_0_0j6 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7412_0_0v (fun _ => activeSpan132) n7412_0_0t6
private theorem n7412_0_0j7 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t7
private theorem n7412_0_0j8 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t8
private theorem n7412_0_0j9 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7412_0_0v (by simp) n7412_0_0t9
private theorem n7412_0_0j4 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7412_valid endpointValue7413_valid endpointPass7412_4
private theorem n7412_0_0j10 : SpanFeatureComponent (atomOwner ⟨7412,by decide⟩) 132 (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) (⟨58408669,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7412_valid endpointValue7413_valid endpointPass7412_10
theorem atomReplay7412 : Numerics.SpanFeatureBounds (atomOwner ⟨7412,by decide⟩) (atomSpan ⟨7412,by decide⟩) (atomLeft ⟨7412,by decide⟩) (atomRight ⟨7412,by decide⟩) := by
  have hs : atomSpan ⟨7412,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7412,by decide⟩ = (⟨3738110381,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7412,by decide⟩ = (⟨58408669,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7412_0_0j0
  · exact n7412_0_0j1
  · exact n7412_0_0j2
  · exact n7412_0_0j3
  · exact n7412_0_0j4
  · exact n7412_0_0j5
  · exact n7412_0_0j6
  · exact n7412_0_0j7
  · exact n7412_0_0j8
  · exact n7412_0_0j9
  · exact n7412_0_0j10
private theorem n7413_0_0j0 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t0
private theorem n7413_0_0j1 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t1
private theorem n7413_0_0j2 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t2
private theorem n7413_0_0j3 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t3
private theorem n7413_0_0j5 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t5
private theorem n7413_0_0j6 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7413_0_0v (fun _ => activeSpan132) n7413_0_0t6
private theorem n7413_0_0j7 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t7
private theorem n7413_0_0j8 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t8
private theorem n7413_0_0j9 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7413_0_0v (by simp) n7413_0_0t9
private theorem n7413_0_0j4 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7413_valid endpointValue7414_valid endpointPass7413_4
private theorem n7413_0_0j10 : SpanFeatureComponent (atomOwner ⟨7413,by decide⟩) 132 (⟨58408669,88473600,by decide,by decide⟩ : ℚ) (⟨138451857,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7413_valid endpointValue7414_valid endpointPass7413_10
theorem atomReplay7413 : Numerics.SpanFeatureBounds (atomOwner ⟨7413,by decide⟩) (atomSpan ⟨7413,by decide⟩) (atomLeft ⟨7413,by decide⟩) (atomRight ⟨7413,by decide⟩) := by
  have hs : atomSpan ⟨7413,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7413,by decide⟩ = (⟨58408669,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7413,by decide⟩ = (⟨138451857,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7413_0_0j0
  · exact n7413_0_0j1
  · exact n7413_0_0j2
  · exact n7413_0_0j3
  · exact n7413_0_0j4
  · exact n7413_0_0j5
  · exact n7413_0_0j6
  · exact n7413_0_0j7
  · exact n7413_0_0j8
  · exact n7413_0_0j9
  · exact n7413_0_0j10
private theorem n7414_0_0j0 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t0
private theorem n7414_0_0j1 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t1
private theorem n7414_0_0j2 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t2
private theorem n7414_0_0j3 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t3
private theorem n7414_0_0j5 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t5
private theorem n7414_0_0j6 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7414_0_0v (fun _ => activeSpan132) n7414_0_0t6
private theorem n7414_0_0j7 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t7
private theorem n7414_0_0j8 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t8
private theorem n7414_0_0j9 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7414_0_0v (by simp) n7414_0_0t9
private theorem n7414_0_0j4 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7414_valid endpointValue7415_valid endpointPass7414_4
private theorem n7414_0_0j10 : SpanFeatureComponent (atomOwner ⟨7414,by decide⟩) 132 (⟨138451857,209715200,by decide,by decide⟩ : ℚ) (⟨467280793,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7414_valid endpointValue7415_valid endpointPass7414_10
theorem atomReplay7414 : Numerics.SpanFeatureBounds (atomOwner ⟨7414,by decide⟩) (atomSpan ⟨7414,by decide⟩) (atomLeft ⟨7414,by decide⟩) (atomRight ⟨7414,by decide⟩) := by
  have hs : atomSpan ⟨7414,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7414,by decide⟩ = (⟨138451857,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7414,by decide⟩ = (⟨467280793,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7414_0_0j0
  · exact n7414_0_0j1
  · exact n7414_0_0j2
  · exact n7414_0_0j3
  · exact n7414_0_0j4
  · exact n7414_0_0j5
  · exact n7414_0_0j6
  · exact n7414_0_0j7
  · exact n7414_0_0j8
  · exact n7414_0_0j9
  · exact n7414_0_0j10
private theorem n7415_0_0j0 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t0
private theorem n7415_0_0j1 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t1
private theorem n7415_0_0j2 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t2
private theorem n7415_0_0j3 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t3
private theorem n7415_0_0j5 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t5
private theorem n7415_0_0j6 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7415_0_0v (fun _ => activeSpan132) n7415_0_0t6
private theorem n7415_0_0j7 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t7
private theorem n7415_0_0j8 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t8
private theorem n7415_0_0j9 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7415_0_0v (by simp) n7415_0_0t9
private theorem n7415_0_0j4 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7415_valid endpointValue7416_valid endpointPass7415_4
private theorem n7415_0_0j10 : SpanFeatureComponent (atomOwner ⟨7415,by decide⟩) 132 (⟨467280793,707788800,by decide,by decide⟩ : ℚ) (⟨149531737,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7415_valid endpointValue7416_valid endpointPass7415_10
theorem atomReplay7415 : Numerics.SpanFeatureBounds (atomOwner ⟨7415,by decide⟩) (atomSpan ⟨7415,by decide⟩) (atomLeft ⟨7415,by decide⟩) (atomRight ⟨7415,by decide⟩) := by
  have hs : atomSpan ⟨7415,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7415,by decide⟩ = (⟨467280793,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7415,by decide⟩ = (⟨149531737,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7415_0_0j0
  · exact n7415_0_0j1
  · exact n7415_0_0j2
  · exact n7415_0_0j3
  · exact n7415_0_0j4
  · exact n7415_0_0j5
  · exact n7415_0_0j6
  · exact n7415_0_0j7
  · exact n7415_0_0j8
  · exact n7415_0_0j9
  · exact n7415_0_0j10
private theorem n7416_0_0j0 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t0
private theorem n7416_0_0j1 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t1
private theorem n7416_0_0j2 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t2
private theorem n7416_0_0j3 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t3
private theorem n7416_0_0j5 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t5
private theorem n7416_0_0j6 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7416_0_0v (fun _ => activeSpan132) n7416_0_0t6
private theorem n7416_0_0j7 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t7
private theorem n7416_0_0j8 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t8
private theorem n7416_0_0j9 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7416_0_0v (by simp) n7416_0_0t9
private theorem n7416_0_0j4 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7416_valid endpointValue7417_valid endpointPass7416_4
private theorem n7416_0_0j10 : SpanFeatureComponent (atomOwner ⟨7416,by decide⟩) 132 (⟨149531737,226492416,by decide,by decide⟩ : ℚ) (⟨33803,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7416_valid endpointValue7417_valid endpointPass7416_10
theorem atomReplay7416 : Numerics.SpanFeatureBounds (atomOwner ⟨7416,by decide⟩) (atomSpan ⟨7416,by decide⟩) (atomLeft ⟨7416,by decide⟩) (atomRight ⟨7416,by decide⟩) := by
  have hs : atomSpan ⟨7416,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7416,by decide⟩ = (⟨149531737,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7416,by decide⟩ = (⟨33803,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7416_0_0j0
  · exact n7416_0_0j1
  · exact n7416_0_0j2
  · exact n7416_0_0j3
  · exact n7416_0_0j4
  · exact n7416_0_0j5
  · exact n7416_0_0j6
  · exact n7416_0_0j7
  · exact n7416_0_0j8
  · exact n7416_0_0j9
  · exact n7416_0_0j10
private theorem n7417_0_0j0 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t0
private theorem n7417_0_0j1 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t1
private theorem n7417_0_0j2 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t2
private theorem n7417_0_0j3 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t3
private theorem n7417_0_0j5 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t5
private theorem n7417_0_0j6 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7417_0_0v (fun _ => activeSpan132) n7417_0_0t6
private theorem n7417_0_0j7 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t7
private theorem n7417_0_0j8 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t8
private theorem n7417_0_0j9 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7417_0_0v (by simp) n7417_0_0t9
private theorem n7417_0_0j4 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7417_valid endpointValue7418_valid endpointPass7417_4
private theorem n7417_0_0j10 : SpanFeatureComponent (atomOwner ⟨7417,by decide⟩) 132 (⟨33803,51200,by decide,by decide⟩ : ℚ) (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7417_valid endpointValue7418_valid endpointPass7417_10
theorem atomReplay7417 : Numerics.SpanFeatureBounds (atomOwner ⟨7417,by decide⟩) (atomSpan ⟨7417,by decide⟩) (atomLeft ⟨7417,by decide⟩) (atomRight ⟨7417,by decide⟩) := by
  have hs : atomSpan ⟨7417,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7417,by decide⟩ = (⟨33803,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7417,by decide⟩ = (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7417_0_0j0
  · exact n7417_0_0j1
  · exact n7417_0_0j2
  · exact n7417_0_0j3
  · exact n7417_0_0j4
  · exact n7417_0_0j5
  · exact n7417_0_0j6
  · exact n7417_0_0j7
  · exact n7417_0_0j8
  · exact n7417_0_0j9
  · exact n7417_0_0j10
private theorem n7418_0_0j0 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t0
private theorem n7418_0_0j1 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t1
private theorem n7418_0_0j2 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t2
private theorem n7418_0_0j3 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t3
private theorem n7418_0_0j5 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t5
private theorem n7418_0_0j6 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7418_0_0v (fun _ => activeSpan132) n7418_0_0t6
private theorem n7418_0_0j7 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t7
private theorem n7418_0_0j8 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t8
private theorem n7418_0_0j9 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7418_0_0v (by simp) n7418_0_0t9
private theorem n7418_0_0j4 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7418_valid endpointValue7419_valid endpointPass7418_4
private theorem n7418_0_0j10 : SpanFeatureComponent (atomOwner ⟨7418,by decide⟩) 132 (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) (⟨467304983,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7418_valid endpointValue7419_valid endpointPass7418_10
theorem atomReplay7418 : Numerics.SpanFeatureBounds (atomOwner ⟨7418,by decide⟩) (atomSpan ⟨7418,by decide⟩) (atomLeft ⟨7418,by decide⟩) (atomRight ⟨7418,by decide⟩) := by
  have hs : atomSpan ⟨7418,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7418,by decide⟩ = (⟨3738390191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7418,by decide⟩ = (⟨467304983,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7418_0_0j0
  · exact n7418_0_0j1
  · exact n7418_0_0j2
  · exact n7418_0_0j3
  · exact n7418_0_0j4
  · exact n7418_0_0j5
  · exact n7418_0_0j6
  · exact n7418_0_0j7
  · exact n7418_0_0j8
  · exact n7418_0_0j9
  · exact n7418_0_0j10
private theorem n7419_0_0j0 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t0
private theorem n7419_0_0j1 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t1
private theorem n7419_0_0j2 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t2
private theorem n7419_0_0j3 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t3
private theorem n7419_0_0j5 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t5
private theorem n7419_0_0j6 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7419_0_0v (fun _ => activeSpan132) n7419_0_0t6
private theorem n7419_0_0j7 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t7
private theorem n7419_0_0j8 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t8
private theorem n7419_0_0j9 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7419_0_0v (by simp) n7419_0_0t9
private theorem n7419_0_0j4 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7419_valid endpointValue7420_valid endpointPass7419_4
private theorem n7419_0_0j10 : SpanFeatureComponent (atomOwner ⟨7419,by decide⟩) 132 (⟨467304983,707788800,by decide,by decide⟩ : ℚ) (⟨138462607,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7419_valid endpointValue7420_valid endpointPass7419_10
theorem atomReplay7419 : Numerics.SpanFeatureBounds (atomOwner ⟨7419,by decide⟩) (atomSpan ⟨7419,by decide⟩) (atomLeft ⟨7419,by decide⟩) (atomRight ⟨7419,by decide⟩) := by
  have hs : atomSpan ⟨7419,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7419,by decide⟩ = (⟨467304983,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7419,by decide⟩ = (⟨138462607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7419_0_0j0
  · exact n7419_0_0j1
  · exact n7419_0_0j2
  · exact n7419_0_0j3
  · exact n7419_0_0j4
  · exact n7419_0_0j5
  · exact n7419_0_0j6
  · exact n7419_0_0j7
  · exact n7419_0_0j8
  · exact n7419_0_0j9
  · exact n7419_0_0j10
private theorem n7420_0_0j0 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t0
private theorem n7420_0_0j1 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t1
private theorem n7420_0_0j2 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t2
private theorem n7420_0_0j3 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t3
private theorem n7420_0_0j5 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t5
private theorem n7420_0_0j6 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7420_0_0v (fun _ => activeSpan132) n7420_0_0t6
private theorem n7420_0_0j7 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t7
private theorem n7420_0_0j8 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t8
private theorem n7420_0_0j9 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7420_0_0v (by simp) n7420_0_0t9
private theorem n7420_0_0j4 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7420_valid endpointValue7421_valid endpointPass7420_4
private theorem n7420_0_0j10 : SpanFeatureComponent (atomOwner ⟨7420,by decide⟩) 132 (⟨138462607,209715200,by decide,by decide⟩ : ℚ) (⟨11682943,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7420_valid endpointValue7421_valid endpointPass7420_10
theorem atomReplay7420 : Numerics.SpanFeatureBounds (atomOwner ⟨7420,by decide⟩) (atomSpan ⟨7420,by decide⟩) (atomLeft ⟨7420,by decide⟩) (atomRight ⟨7420,by decide⟩) := by
  have hs : atomSpan ⟨7420,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7420,by decide⟩ = (⟨138462607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7420,by decide⟩ = (⟨11682943,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7420_0_0j0
  · exact n7420_0_0j1
  · exact n7420_0_0j2
  · exact n7420_0_0j3
  · exact n7420_0_0j4
  · exact n7420_0_0j5
  · exact n7420_0_0j6
  · exact n7420_0_0j7
  · exact n7420_0_0j8
  · exact n7420_0_0j9
  · exact n7420_0_0j10
private theorem n7421_0_0j0 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t0
private theorem n7421_0_0j1 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t1
private theorem n7421_0_0j2 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t2
private theorem n7421_0_0j3 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t3
private theorem n7421_0_0j5 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t5
private theorem n7421_0_0j6 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7421_0_0v (fun _ => activeSpan132) n7421_0_0t6
private theorem n7421_0_0j7 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t7
private theorem n7421_0_0j8 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t8
private theorem n7421_0_0j9 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7421_0_0v (by simp) n7421_0_0t9
private theorem n7421_0_0j4 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7421_valid endpointValue7422_valid endpointPass7421_4
private theorem n7421_0_0j10 : SpanFeatureComponent (atomOwner ⟨7421,by decide⟩) 132 (⟨11682943,17694720,by decide,by decide⟩ : ℚ) (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7421_valid endpointValue7422_valid endpointPass7421_10
theorem atomReplay7421 : Numerics.SpanFeatureBounds (atomOwner ⟨7421,by decide⟩) (atomSpan ⟨7421,by decide⟩) (atomLeft ⟨7421,by decide⟩) (atomRight ⟨7421,by decide⟩) := by
  have hs : atomSpan ⟨7421,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7421,by decide⟩ = (⟨11682943,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7421,by decide⟩ = (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7421_0_0j0
  · exact n7421_0_0j1
  · exact n7421_0_0j2
  · exact n7421_0_0j3
  · exact n7421_0_0j4
  · exact n7421_0_0j5
  · exact n7421_0_0j6
  · exact n7421_0_0j7
  · exact n7421_0_0j8
  · exact n7421_0_0j9
  · exact n7421_0_0j10
private theorem n7422_0_0j0 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t0
private theorem n7422_0_0j1 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t1
private theorem n7422_0_0j2 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t2
private theorem n7422_0_0j3 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t3
private theorem n7422_0_0j5 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t5
private theorem n7422_0_0j6 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7422_0_0v (fun _ => activeSpan132) n7422_0_0t6
private theorem n7422_0_0j7 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t7
private theorem n7422_0_0j8 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t8
private theorem n7422_0_0j9 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7422_0_0v (by simp) n7422_0_0t9
private theorem n7422_0_0j4 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7422_valid endpointValue7423_valid endpointPass7422_4
private theorem n7422_0_0j10 : SpanFeatureComponent (atomOwner ⟨7422,by decide⟩) 132 (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) (⟨17308551,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7422_valid endpointValue7423_valid endpointPass7422_10
theorem atomReplay7422 : Numerics.SpanFeatureBounds (atomOwner ⟨7422,by decide⟩) (atomSpan ⟨7422,by decide⟩) (atomLeft ⟨7422,by decide⟩) (atomRight ⟨7422,by decide⟩) := by
  have hs : atomSpan ⟨7422,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7422,by decide⟩ = (⟨3738593971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7422,by decide⟩ = (⟨17308551,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7422_0_0j0
  · exact n7422_0_0j1
  · exact n7422_0_0j2
  · exact n7422_0_0j3
  · exact n7422_0_0j4
  · exact n7422_0_0j5
  · exact n7422_0_0j6
  · exact n7422_0_0j7
  · exact n7422_0_0j8
  · exact n7422_0_0j9
  · exact n7422_0_0j10
private theorem n7423_0_0j0 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t0
private theorem n7423_0_0j1 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t1
private theorem n7423_0_0j2 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t2
private theorem n7423_0_0j3 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t3
private theorem n7423_0_0j5 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t5
private theorem n7423_0_0j6 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7423_0_0v (fun _ => activeSpan132) n7423_0_0t6
private theorem n7423_0_0j7 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t7
private theorem n7423_0_0j8 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t8
private theorem n7423_0_0j9 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7423_0_0v (by simp) n7423_0_0t9
private theorem n7423_0_0j4 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7423_valid endpointValue7424_valid endpointPass7423_4
private theorem n7423_0_0j10 : SpanFeatureComponent (atomOwner ⟨7423,by decide⟩) 132 (⟨17308551,26214400,by decide,by decide⟩ : ℚ) (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7423_valid endpointValue7424_valid endpointPass7423_10
theorem atomReplay7423 : Numerics.SpanFeatureBounds (atomOwner ⟨7423,by decide⟩) (atomSpan ⟨7423,by decide⟩) (atomLeft ⟨7423,by decide⟩) (atomRight ⟨7423,by decide⟩) := by
  have hs : atomSpan ⟨7423,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7423,by decide⟩ = (⟨17308551,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7423,by decide⟩ = (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7423_0_0j0
  · exact n7423_0_0j1
  · exact n7423_0_0j2
  · exact n7423_0_0j3
  · exact n7423_0_0j4
  · exact n7423_0_0j5
  · exact n7423_0_0j6
  · exact n7423_0_0j7
  · exact n7423_0_0j8
  · exact n7423_0_0j9
  · exact n7423_0_0j10

theorem replayPart231 : CoversIndices AtomReplayed 7392 7424 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7392 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7392
  · intro h
    exact atomReplay7393
  · intro h
    exact atomReplay7394
  · intro h
    exact atomReplay7395
  · intro h
    exact atomReplay7396
  · intro h
    exact atomReplay7397
  · intro h
    exact atomReplay7398
  · intro h
    exact atomReplay7399
  · intro h
    exact atomReplay7400
  · intro h
    exact atomReplay7401
  · intro h
    exact atomReplay7402
  · intro h
    exact atomReplay7403
  · intro h
    exact atomReplay7404
  · intro h
    exact atomReplay7405
  · intro h
    exact atomReplay7406
  · intro h
    exact atomReplay7407
  · intro h
    exact atomReplay7408
  · intro h
    exact atomReplay7409
  · intro h
    exact atomReplay7410
  · intro h
    exact atomReplay7411
  · intro h
    exact atomReplay7412
  · intro h
    exact atomReplay7413
  · intro h
    exact atomReplay7414
  · intro h
    exact atomReplay7415
  · intro h
    exact atomReplay7416
  · intro h
    exact atomReplay7417
  · intro h
    exact atomReplay7418
  · intro h
    exact atomReplay7419
  · intro h
    exact atomReplay7420
  · intro h
    exact atomReplay7421
  · intro h
    exact atomReplay7422
  · intro h
    exact atomReplay7423
end Frankl.CertificateFeature
