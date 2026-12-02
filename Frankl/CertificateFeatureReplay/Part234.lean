import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part234
import Frankl.CertificateFeatureReplay.Part232
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7488_0_0j0 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t0
private theorem n7488_0_0j1 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t1
private theorem n7488_0_0j2 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t2
private theorem n7488_0_0j3 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t3
private theorem n7488_0_0j5 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t5
private theorem n7488_0_0j6 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7488_0_0v (fun _ => activeSpan132) n7488_0_0t6
private theorem n7488_0_0j7 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t7
private theorem n7488_0_0j8 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t8
private theorem n7488_0_0j9 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7488_0_0v (by simp) n7488_0_0t9
private theorem n7488_0_0j4 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7488_valid endpointValue7489_valid endpointPass7488_4
private theorem n7488_0_0j10 : SpanFeatureComponent (atomOwner ⟨7488,by decide⟩) 132 (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7488_valid endpointValue7489_valid endpointPass7488_10
theorem atomReplay7488 : Numerics.SpanFeatureBounds (atomOwner ⟨7488,by decide⟩) (atomSpan ⟨7488,by decide⟩) (atomLeft ⟨7488,by decide⟩) (atomRight ⟨7488,by decide⟩) := by
  have hs : atomSpan ⟨7488,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7488,by decide⟩ = (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7488,by decide⟩ = (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7488_0_0j0
  · exact n7488_0_0j1
  · exact n7488_0_0j2
  · exact n7488_0_0j3
  · exact n7488_0_0j4
  · exact n7488_0_0j5
  · exact n7488_0_0j6
  · exact n7488_0_0j7
  · exact n7488_0_0j8
  · exact n7488_0_0j9
  · exact n7488_0_0j10
private theorem n7489_0_0j0 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t0
private theorem n7489_0_0j1 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t1
private theorem n7489_0_0j2 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t2
private theorem n7489_0_0j3 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t3
private theorem n7489_0_0j5 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t5
private theorem n7489_0_0j6 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7489_0_0v (fun _ => activeSpan132) n7489_0_0t6
private theorem n7489_0_0j7 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t7
private theorem n7489_0_0j8 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t8
private theorem n7489_0_0j9 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7489_0_0v (by simp) n7489_0_0t9
private theorem n7489_0_0j4 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7489_valid endpointValue7490_valid endpointPass7489_4
private theorem n7489_0_0j10 : SpanFeatureComponent (atomOwner ⟨7489,by decide⟩) 132 (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7489_valid endpointValue7490_valid endpointPass7489_10
theorem atomReplay7489 : Numerics.SpanFeatureBounds (atomOwner ⟨7489,by decide⟩) (atomSpan ⟨7489,by decide⟩) (atomLeft ⟨7489,by decide⟩) (atomRight ⟨7489,by decide⟩) := by
  have hs : atomSpan ⟨7489,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7489,by decide⟩ = (⟨3740982391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7489,by decide⟩ = (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7489_0_0j0
  · exact n7489_0_0j1
  · exact n7489_0_0j2
  · exact n7489_0_0j3
  · exact n7489_0_0j4
  · exact n7489_0_0j5
  · exact n7489_0_0j6
  · exact n7489_0_0j7
  · exact n7489_0_0j8
  · exact n7489_0_0j9
  · exact n7489_0_0j10
private theorem n7490_0_0j0 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t0
private theorem n7490_0_0j1 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t1
private theorem n7490_0_0j2 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t2
private theorem n7490_0_0j3 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t3
private theorem n7490_0_0j5 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t5
private theorem n7490_0_0j6 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7490_0_0v (fun _ => activeSpan132) n7490_0_0t6
private theorem n7490_0_0j7 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t7
private theorem n7490_0_0j8 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t8
private theorem n7490_0_0j9 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7490_0_0v (by simp) n7490_0_0t9
private theorem n7490_0_0j4 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7490_valid endpointValue7491_valid endpointPass7490_4
private theorem n7490_0_0j10 : SpanFeatureComponent (atomOwner ⟨7490,by decide⟩) 132 (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) (⟨17319729,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7490_valid endpointValue7491_valid endpointPass7490_10
theorem atomReplay7490 : Numerics.SpanFeatureBounds (atomOwner ⟨7490,by decide⟩) (atomSpan ⟨7490,by decide⟩) (atomLeft ⟨7490,by decide⟩) (atomRight ⟨7490,by decide⟩) := by
  have hs : atomSpan ⟨7490,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7490,by decide⟩ = (⟨5985634961,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7490,by decide⟩ = (⟨17319729,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7490_0_0j0
  · exact n7490_0_0j1
  · exact n7490_0_0j2
  · exact n7490_0_0j3
  · exact n7490_0_0j4
  · exact n7490_0_0j5
  · exact n7490_0_0j6
  · exact n7490_0_0j7
  · exact n7490_0_0j8
  · exact n7490_0_0j9
  · exact n7490_0_0j10
private theorem n7491_0_0j0 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t0
private theorem n7491_0_0j1 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t1
private theorem n7491_0_0j2 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t2
private theorem n7491_0_0j3 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t3
private theorem n7491_0_0j5 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t5
private theorem n7491_0_0j6 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7491_0_0v (fun _ => activeSpan132) n7491_0_0t6
private theorem n7491_0_0j7 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t7
private theorem n7491_0_0j8 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t8
private theorem n7491_0_0j9 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7491_0_0v (by simp) n7491_0_0t9
private theorem n7491_0_0j4 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7491_valid endpointValue7492_valid endpointPass7491_4
private theorem n7491_0_0j10 : SpanFeatureComponent (atomOwner ⟨7491,by decide⟩) 132 (⟨17319729,26214400,by decide,by decide⟩ : ℚ) (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7491_valid endpointValue7492_valid endpointPass7491_10
theorem atomReplay7491 : Numerics.SpanFeatureBounds (atomOwner ⟨7491,by decide⟩) (atomSpan ⟨7491,by decide⟩) (atomLeft ⟨7491,by decide⟩) (atomRight ⟨7491,by decide⟩) := by
  have hs : atomSpan ⟨7491,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7491,by decide⟩ = (⟨17319729,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7491,by decide⟩ = (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7491_0_0j0
  · exact n7491_0_0j1
  · exact n7491_0_0j2
  · exact n7491_0_0j3
  · exact n7491_0_0j4
  · exact n7491_0_0j5
  · exact n7491_0_0j6
  · exact n7491_0_0j7
  · exact n7491_0_0j8
  · exact n7491_0_0j9
  · exact n7491_0_0j10
private theorem n7492_0_0j0 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t0
private theorem n7492_0_0j1 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t1
private theorem n7492_0_0j2 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t2
private theorem n7492_0_0j3 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t3
private theorem n7492_0_0j5 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t5
private theorem n7492_0_0j6 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7492_0_0v (fun _ => activeSpan132) n7492_0_0t6
private theorem n7492_0_0j7 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t7
private theorem n7492_0_0j8 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t8
private theorem n7492_0_0j9 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7492_0_0v (by simp) n7492_0_0t9
private theorem n7492_0_0j4 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7492_valid endpointValue7493_valid endpointPass7492_4
private theorem n7492_0_0j10 : SpanFeatureComponent (atomOwner ⟨7492,by decide⟩) 132 (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7492_valid endpointValue7493_valid endpointPass7492_10
theorem atomReplay7492 : Numerics.SpanFeatureBounds (atomOwner ⟨7492,by decide⟩) (atomSpan ⟨7492,by decide⟩) (atomLeft ⟨7492,by decide⟩) (atomRight ⟨7492,by decide⟩) := by
  have hs : atomSpan ⟨7492,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7492,by decide⟩ = (⟨29928809843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7492,by decide⟩ = (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7492_0_0j0
  · exact n7492_0_0j1
  · exact n7492_0_0j2
  · exact n7492_0_0j3
  · exact n7492_0_0j4
  · exact n7492_0_0j5
  · exact n7492_0_0j6
  · exact n7492_0_0j7
  · exact n7492_0_0j8
  · exact n7492_0_0j9
  · exact n7492_0_0j10
private theorem n7493_0_0j0 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t0
private theorem n7493_0_0j1 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t1
private theorem n7493_0_0j2 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t2
private theorem n7493_0_0j3 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t3
private theorem n7493_0_0j5 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t5
private theorem n7493_0_0j6 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7493_0_0v (fun _ => activeSpan132) n7493_0_0t6
private theorem n7493_0_0j7 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t7
private theorem n7493_0_0j8 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t8
private theorem n7493_0_0j9 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7493_0_0v (by simp) n7493_0_0t9
private theorem n7493_0_0j4 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7493_valid endpointValue7494_valid endpointPass7493_4
private theorem n7493_0_0j10 : SpanFeatureComponent (atomOwner ⟨7493,by decide⟩) 132 (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7493_valid endpointValue7494_valid endpointPass7493_10
theorem atomReplay7493 : Numerics.SpanFeatureBounds (atomOwner ⟨7493,by decide⟩) (atomSpan ⟨7493,by decide⟩) (atomLeft ⟨7493,by decide⟩) (atomRight ⟨7493,by decide⟩) := by
  have hs : atomSpan ⟨7493,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7493,by decide⟩ = (⟨3741141149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7493,by decide⟩ = (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7493_0_0j0
  · exact n7493_0_0j1
  · exact n7493_0_0j2
  · exact n7493_0_0j3
  · exact n7493_0_0j4
  · exact n7493_0_0j5
  · exact n7493_0_0j6
  · exact n7493_0_0j7
  · exact n7493_0_0j8
  · exact n7493_0_0j9
  · exact n7493_0_0j10
private theorem n7494_0_0j0 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t0
private theorem n7494_0_0j1 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t1
private theorem n7494_0_0j2 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t2
private theorem n7494_0_0j3 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t3
private theorem n7494_0_0j5 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t5
private theorem n7494_0_0j6 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7494_0_0v (fun _ => activeSpan132) n7494_0_0t6
private theorem n7494_0_0j7 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t7
private theorem n7494_0_0j8 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t8
private theorem n7494_0_0j9 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7494_0_0v (by simp) n7494_0_0t9
private theorem n7494_0_0j4 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7494_valid endpointValue7495_valid endpointPass7494_4
private theorem n7494_0_0j10 : SpanFeatureComponent (atomOwner ⟨7494,by decide⟩) 132 (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) (⟨11691317,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7494_valid endpointValue7495_valid endpointPass7494_10
theorem atomReplay7494 : Numerics.SpanFeatureBounds (atomOwner ⟨7494,by decide⟩) (atomSpan ⟨7494,by decide⟩) (atomLeft ⟨7494,by decide⟩) (atomRight ⟨7494,by decide⟩) := by
  have hs : atomSpan ⟨7494,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7494,by decide⟩ = (⟨1108498139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7494,by decide⟩ = (⟨11691317,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7494_0_0j0
  · exact n7494_0_0j1
  · exact n7494_0_0j2
  · exact n7494_0_0j3
  · exact n7494_0_0j4
  · exact n7494_0_0j5
  · exact n7494_0_0j6
  · exact n7494_0_0j7
  · exact n7494_0_0j8
  · exact n7494_0_0j9
  · exact n7494_0_0j10
private theorem n7495_0_0j0 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t0
private theorem n7495_0_0j1 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t1
private theorem n7495_0_0j2 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t2
private theorem n7495_0_0j3 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t3
private theorem n7495_0_0j5 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t5
private theorem n7495_0_0j6 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7495_0_0v (fun _ => activeSpan132) n7495_0_0t6
private theorem n7495_0_0j7 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t7
private theorem n7495_0_0j8 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t8
private theorem n7495_0_0j9 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7495_0_0v (by simp) n7495_0_0t9
private theorem n7495_0_0j4 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7495_valid endpointValue7496_valid endpointPass7495_4
private theorem n7495_0_0j10 : SpanFeatureComponent (atomOwner ⟨7495,by decide⟩) 132 (⟨11691317,17694720,by decide,by decide⟩ : ℚ) (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7495_valid endpointValue7496_valid endpointPass7495_10
theorem atomReplay7495 : Numerics.SpanFeatureBounds (atomOwner ⟨7495,by decide⟩) (atomSpan ⟨7495,by decide⟩) (atomLeft ⟨7495,by decide⟩) (atomRight ⟨7495,by decide⟩) := by
  have hs : atomSpan ⟨7495,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7495,by decide⟩ = (⟨11691317,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7495,by decide⟩ = (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7495_0_0j0
  · exact n7495_0_0j1
  · exact n7495_0_0j2
  · exact n7495_0_0j3
  · exact n7495_0_0j4
  · exact n7495_0_0j5
  · exact n7495_0_0j6
  · exact n7495_0_0j7
  · exact n7495_0_0j8
  · exact n7495_0_0j9
  · exact n7495_0_0j10
private theorem n7496_0_0j0 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t0
private theorem n7496_0_0j1 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t1
private theorem n7496_0_0j2 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t2
private theorem n7496_0_0j3 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t3
private theorem n7496_0_0j5 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t5
private theorem n7496_0_0j6 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7496_0_0v (fun _ => activeSpan132) n7496_0_0t6
private theorem n7496_0_0j7 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t7
private theorem n7496_0_0j8 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t8
private theorem n7496_0_0j9 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7496_0_0v (by simp) n7496_0_0t9
private theorem n7496_0_0j4 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7496_valid endpointValue7497_valid endpointPass7496_4
private theorem n7496_0_0j10 : SpanFeatureComponent (atomOwner ⟨7496,by decide⟩) 132 (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) (⟨138566753,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7496_valid endpointValue7497_valid endpointPass7496_10
theorem atomReplay7496 : Numerics.SpanFeatureBounds (atomOwner ⟨7496,by decide⟩) (atomSpan ⟨7496,by decide⟩) (atomLeft ⟨7496,by decide⟩) (atomRight ⟨7496,by decide⟩) := by
  have hs : atomSpan ⟨7496,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7496,by decide⟩ = (⟨29930094487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7496,by decide⟩ = (⟨138566753,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7496_0_0j0
  · exact n7496_0_0j1
  · exact n7496_0_0j2
  · exact n7496_0_0j3
  · exact n7496_0_0j4
  · exact n7496_0_0j5
  · exact n7496_0_0j6
  · exact n7496_0_0j7
  · exact n7496_0_0j8
  · exact n7496_0_0j9
  · exact n7496_0_0j10
private theorem n7497_0_0j0 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t0
private theorem n7497_0_0j1 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t1
private theorem n7497_0_0j2 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t2
private theorem n7497_0_0j3 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t3
private theorem n7497_0_0j5 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t5
private theorem n7497_0_0j6 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7497_0_0v (fun _ => activeSpan132) n7497_0_0t6
private theorem n7497_0_0j7 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t7
private theorem n7497_0_0j8 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t8
private theorem n7497_0_0j9 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7497_0_0v (by simp) n7497_0_0t9
private theorem n7497_0_0j4 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7497_valid endpointValue7498_valid endpointPass7497_4
private theorem n7497_0_0j10 : SpanFeatureComponent (atomOwner ⟨7497,by decide⟩) 132 (⟨138566753,209715200,by decide,by decide⟩ : ℚ) (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7497_valid endpointValue7498_valid endpointPass7497_10
theorem atomReplay7497 : Numerics.SpanFeatureBounds (atomOwner ⟨7497,by decide⟩) (atomSpan ⟨7497,by decide⟩) (atomLeft ⟨7497,by decide⟩) (atomRight ⟨7497,by decide⟩) := by
  have hs : atomSpan ⟨7497,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7497,by decide⟩ = (⟨138566753,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7497,by decide⟩ = (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7497_0_0j0
  · exact n7497_0_0j1
  · exact n7497_0_0j2
  · exact n7497_0_0j3
  · exact n7497_0_0j4
  · exact n7497_0_0j5
  · exact n7497_0_0j6
  · exact n7497_0_0j7
  · exact n7497_0_0j8
  · exact n7497_0_0j9
  · exact n7497_0_0j10
private theorem n7498_0_0j0 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t0
private theorem n7498_0_0j1 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t1
private theorem n7498_0_0j2 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t2
private theorem n7498_0_0j3 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t3
private theorem n7498_0_0j5 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t5
private theorem n7498_0_0j6 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7498_0_0v (fun _ => activeSpan132) n7498_0_0t6
private theorem n7498_0_0j7 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t7
private theorem n7498_0_0j8 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t8
private theorem n7498_0_0j9 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7498_0_0v (by simp) n7498_0_0t9
private theorem n7498_0_0j4 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7498_valid endpointValue7499_valid endpointPass7498_4
private theorem n7498_0_0j10 : SpanFeatureComponent (atomOwner ⟨7498,by decide⟩) 132 (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) (⟨467672977,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7498_valid endpointValue7499_valid endpointPass7498_10
theorem atomReplay7498 : Numerics.SpanFeatureBounds (atomOwner ⟨7498,by decide⟩) (atomSpan ⟨7498,by decide⟩) (atomLeft ⟨7498,by decide⟩) (atomRight ⟨7498,by decide⟩) := by
  have hs : atomSpan ⟨7498,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7498,by decide⟩ = (⟨29930743997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7498,by decide⟩ = (⟨467672977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7498_0_0j0
  · exact n7498_0_0j1
  · exact n7498_0_0j2
  · exact n7498_0_0j3
  · exact n7498_0_0j4
  · exact n7498_0_0j5
  · exact n7498_0_0j6
  · exact n7498_0_0j7
  · exact n7498_0_0j8
  · exact n7498_0_0j9
  · exact n7498_0_0j10
private theorem n7499_0_0j0 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t0
private theorem n7499_0_0j1 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t1
private theorem n7499_0_0j2 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t2
private theorem n7499_0_0j3 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t3
private theorem n7499_0_0j5 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t5
private theorem n7499_0_0j6 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7499_0_0v (fun _ => activeSpan132) n7499_0_0t6
private theorem n7499_0_0j7 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t7
private theorem n7499_0_0j8 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t8
private theorem n7499_0_0j9 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7499_0_0v (by simp) n7499_0_0t9
private theorem n7499_0_0j4 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7499_valid endpointValue7500_valid endpointPass7499_4
private theorem n7499_0_0j10 : SpanFeatureComponent (atomOwner ⟨7499,by decide⟩) 132 (⟨467672977,707788800,by decide,by decide⟩ : ℚ) (⟨221714061,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7499_valid endpointValue7500_valid endpointPass7499_10
theorem atomReplay7499 : Numerics.SpanFeatureBounds (atomOwner ⟨7499,by decide⟩) (atomSpan ⟨7499,by decide⟩) (atomLeft ⟨7499,by decide⟩) (atomRight ⟨7499,by decide⟩) := by
  have hs : atomSpan ⟨7499,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7499,by decide⟩ = (⟨467672977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7499,by decide⟩ = (⟨221714061,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7499_0_0j0
  · exact n7499_0_0j1
  · exact n7499_0_0j2
  · exact n7499_0_0j3
  · exact n7499_0_0j4
  · exact n7499_0_0j5
  · exact n7499_0_0j6
  · exact n7499_0_0j7
  · exact n7499_0_0j8
  · exact n7499_0_0j9
  · exact n7499_0_0j10
private theorem n7500_0_0j0 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t0
private theorem n7500_0_0j1 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t1
private theorem n7500_0_0j2 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t2
private theorem n7500_0_0j3 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t3
private theorem n7500_0_0j5 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t5
private theorem n7500_0_0j6 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7500_0_0v (fun _ => activeSpan132) n7500_0_0t6
private theorem n7500_0_0j7 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t7
private theorem n7500_0_0j8 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t8
private theorem n7500_0_0j9 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7500_0_0v (by simp) n7500_0_0t9
private theorem n7500_0_0j4 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7500_valid endpointValue7501_valid endpointPass7500_4
private theorem n7500_0_0j10 : SpanFeatureComponent (atomOwner ⟨7500,by decide⟩) 132 (⟨221714061,335544320,by decide,by decide⟩ : ℚ) (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7500_valid endpointValue7501_valid endpointPass7500_10
theorem atomReplay7500 : Numerics.SpanFeatureBounds (atomOwner ⟨7500,by decide⟩) (atomSpan ⟨7500,by decide⟩) (atomLeft ⟨7500,by decide⟩) (atomRight ⟨7500,by decide⟩) := by
  have hs : atomSpan ⟨7500,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7500,by decide⟩ = (⟨221714061,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7500,by decide⟩ = (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7500_0_0j0
  · exact n7500_0_0j1
  · exact n7500_0_0j2
  · exact n7500_0_0j3
  · exact n7500_0_0j4
  · exact n7500_0_0j5
  · exact n7500_0_0j6
  · exact n7500_0_0j7
  · exact n7500_0_0j8
  · exact n7500_0_0j9
  · exact n7500_0_0j10
private theorem n7501_0_0j0 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t0
private theorem n7501_0_0j1 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t1
private theorem n7501_0_0j2 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t2
private theorem n7501_0_0j3 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t3
private theorem n7501_0_0j5 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t5
private theorem n7501_0_0j6 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7501_0_0v (fun _ => activeSpan132) n7501_0_0t6
private theorem n7501_0_0j7 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t7
private theorem n7501_0_0j8 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t8
private theorem n7501_0_0j9 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7501_0_0v (by simp) n7501_0_0t9
private theorem n7501_0_0j4 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7501_valid endpointValue7502_valid endpointPass7501_4
private theorem n7501_0_0j10 : SpanFeatureComponent (atomOwner ⟨7501,by decide⟩) 132 (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7501_valid endpointValue7502_valid endpointPass7501_10
theorem atomReplay7501 : Numerics.SpanFeatureBounds (atomOwner ⟨7501,by decide⟩) (atomSpan ⟨7501,by decide⟩) (atomLeft ⟨7501,by decide⟩) (atomRight ⟨7501,by decide⟩) := by
  have hs : atomSpan ⟨7501,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7501,by decide⟩ = (⟨3741465889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7501,by decide⟩ = (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7501_0_0j0
  · exact n7501_0_0j1
  · exact n7501_0_0j2
  · exact n7501_0_0j3
  · exact n7501_0_0j4
  · exact n7501_0_0j5
  · exact n7501_0_0j6
  · exact n7501_0_0j7
  · exact n7501_0_0j8
  · exact n7501_0_0j9
  · exact n7501_0_0j10
private theorem n7502_0_0j0 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t0
private theorem n7502_0_0j1 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t1
private theorem n7502_0_0j2 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t2
private theorem n7502_0_0j3 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t3
private theorem n7502_0_0j5 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t5
private theorem n7502_0_0j6 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7502_0_0v (fun _ => activeSpan132) n7502_0_0t6
private theorem n7502_0_0j7 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t7
private theorem n7502_0_0j8 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t8
private theorem n7502_0_0j9 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7502_0_0v (by simp) n7502_0_0t9
private theorem n7502_0_0j4 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7502_valid endpointValue7503_valid endpointPass7502_4
private theorem n7502_0_0j10 : SpanFeatureComponent (atomOwner ⟨7502,by decide⟩) 132 (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) (⟨4229,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7502_valid endpointValue7503_valid endpointPass7502_10
theorem atomReplay7502 : Numerics.SpanFeatureBounds (atomOwner ⟨7502,by decide⟩) (atomSpan ⟨7502,by decide⟩) (atomLeft ⟨7502,by decide⟩) (atomRight ⟨7502,by decide⟩) := by
  have hs : atomSpan ⟨7502,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7502,by decide⟩ = (⟨29932057153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7502,by decide⟩ = (⟨4229,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7502_0_0j0
  · exact n7502_0_0j1
  · exact n7502_0_0j2
  · exact n7502_0_0j3
  · exact n7502_0_0j4
  · exact n7502_0_0j5
  · exact n7502_0_0j6
  · exact n7502_0_0j7
  · exact n7502_0_0j8
  · exact n7502_0_0j9
  · exact n7502_0_0j10
private theorem n7503_0_0j0 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t0
private theorem n7503_0_0j1 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t1
private theorem n7503_0_0j2 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t2
private theorem n7503_0_0j3 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t3
private theorem n7503_0_0j5 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t5
private theorem n7503_0_0j6 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7503_0_0v (fun _ => activeSpan132) n7503_0_0t6
private theorem n7503_0_0j7 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t7
private theorem n7503_0_0j8 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t8
private theorem n7503_0_0j9 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7503_0_0v (by simp) n7503_0_0t9
private theorem n7503_0_0j4 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7503_valid endpointValue7504_valid endpointPass7503_4
private theorem n7503_0_0j10 : SpanFeatureComponent (atomOwner ⟨7503,by decide⟩) 132 (⟨4229,6400,by decide,by decide⟩ : ℚ) (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7503_valid endpointValue7504_valid endpointPass7503_10
theorem atomReplay7503 : Numerics.SpanFeatureBounds (atomOwner ⟨7503,by decide⟩) (atomSpan ⟨7503,by decide⟩) (atomLeft ⟨7503,by decide⟩) (atomRight ⟨7503,by decide⟩) := by
  have hs : atomSpan ⟨7503,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7503,by decide⟩ = (⟨4229,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7503,by decide⟩ = (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7503_0_0j0
  · exact n7503_0_0j1
  · exact n7503_0_0j2
  · exact n7503_0_0j3
  · exact n7503_0_0j4
  · exact n7503_0_0j5
  · exact n7503_0_0j6
  · exact n7503_0_0j7
  · exact n7503_0_0j8
  · exact n7503_0_0j9
  · exact n7503_0_0j10
private theorem n7504_0_0j0 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t0
private theorem n7504_0_0j1 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t1
private theorem n7504_0_0j2 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t2
private theorem n7504_0_0j3 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t3
private theorem n7504_0_0j5 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t5
private theorem n7504_0_0j6 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7504_0_0v (fun _ => activeSpan132) n7504_0_0t6
private theorem n7504_0_0j7 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t7
private theorem n7504_0_0j8 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t8
private theorem n7504_0_0j9 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7504_0_0v (by simp) n7504_0_0t9
private theorem n7504_0_0j4 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7504_valid endpointValue7505_valid endpointPass7504_4
private theorem n7504_0_0j10 : SpanFeatureComponent (atomOwner ⟨7504,by decide⟩) 132 (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) (⟨149665271,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7504_valid endpointValue7505_valid endpointPass7504_10
theorem atomReplay7504 : Numerics.SpanFeatureBounds (atomOwner ⟨7504,by decide⟩) (atomSpan ⟨7504,by decide⟩) (atomLeft ⟨7504,by decide⟩) (atomRight ⟨7504,by decide⟩) := by
  have hs : atomSpan ⟨7504,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7504,by decide⟩ = (⟨29932720703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7504,by decide⟩ = (⟨149665271,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7504_0_0j0
  · exact n7504_0_0j1
  · exact n7504_0_0j2
  · exact n7504_0_0j3
  · exact n7504_0_0j4
  · exact n7504_0_0j5
  · exact n7504_0_0j6
  · exact n7504_0_0j7
  · exact n7504_0_0j8
  · exact n7504_0_0j9
  · exact n7504_0_0j10
private theorem n7505_0_0j0 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t0
private theorem n7505_0_0j1 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t1
private theorem n7505_0_0j2 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t2
private theorem n7505_0_0j3 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t3
private theorem n7505_0_0j5 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t5
private theorem n7505_0_0j6 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7505_0_0v (fun _ => activeSpan132) n7505_0_0t6
private theorem n7505_0_0j7 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t7
private theorem n7505_0_0j8 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t8
private theorem n7505_0_0j9 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7505_0_0v (by simp) n7505_0_0t9
private theorem n7505_0_0j4 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7505_valid endpointValue7506_valid endpointPass7505_4
private theorem n7505_0_0j10 : SpanFeatureComponent (atomOwner ⟨7505,by decide⟩) 132 (⟨149665271,226492416,by decide,by decide⟩ : ℚ) (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7505_valid endpointValue7506_valid endpointPass7505_10
theorem atomReplay7505 : Numerics.SpanFeatureBounds (atomOwner ⟨7505,by decide⟩) (atomSpan ⟨7505,by decide⟩) (atomLeft ⟨7505,by decide⟩) (atomRight ⟨7505,by decide⟩) := by
  have hs : atomSpan ⟨7505,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7505,by decide⟩ = (⟨149665271,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7505,by decide⟩ = (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7505_0_0j0
  · exact n7505_0_0j1
  · exact n7505_0_0j2
  · exact n7505_0_0j3
  · exact n7505_0_0j4
  · exact n7505_0_0j5
  · exact n7505_0_0j6
  · exact n7505_0_0j7
  · exact n7505_0_0j8
  · exact n7505_0_0j9
  · exact n7505_0_0j10
private theorem n7506_0_0j0 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t0
private theorem n7506_0_0j1 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t1
private theorem n7506_0_0j2 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t2
private theorem n7506_0_0j3 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t3
private theorem n7506_0_0j5 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t5
private theorem n7506_0_0j6 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7506_0_0v (fun _ => activeSpan132) n7506_0_0t6
private theorem n7506_0_0j7 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t7
private theorem n7506_0_0j8 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t8
private theorem n7506_0_0j9 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7506_0_0v (by simp) n7506_0_0t9
private theorem n7506_0_0j4 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7506_valid endpointValue7507_valid endpointPass7506_4
private theorem n7506_0_0j10 : SpanFeatureComponent (atomOwner ⟨7506,by decide⟩) 132 (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) (⟨467714447,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7506_valid endpointValue7507_valid endpointPass7506_10
theorem atomReplay7506 : Numerics.SpanFeatureBounds (atomOwner ⟨7506,by decide⟩) (atomSpan ⟨7506,by decide⟩) (atomLeft ⟨7506,by decide⟩) (atomRight ⟨7506,by decide⟩) := by
  have hs : atomSpan ⟨7506,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7506,by decide⟩ = (⟨1108644031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7506,by decide⟩ = (⟨467714447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7506_0_0j0
  · exact n7506_0_0j1
  · exact n7506_0_0j2
  · exact n7506_0_0j3
  · exact n7506_0_0j4
  · exact n7506_0_0j5
  · exact n7506_0_0j6
  · exact n7506_0_0j7
  · exact n7506_0_0j8
  · exact n7506_0_0j9
  · exact n7506_0_0j10
private theorem n7507_0_0j0 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t0
private theorem n7507_0_0j1 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t1
private theorem n7507_0_0j2 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t2
private theorem n7507_0_0j3 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t3
private theorem n7507_0_0j5 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t5
private theorem n7507_0_0j6 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7507_0_0v (fun _ => activeSpan132) n7507_0_0t6
private theorem n7507_0_0j7 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t7
private theorem n7507_0_0j8 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t8
private theorem n7507_0_0j9 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7507_0_0v (by simp) n7507_0_0t9
private theorem n7507_0_0j4 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7507_valid endpointValue7508_valid endpointPass7507_4
private theorem n7507_0_0j10 : SpanFeatureComponent (atomOwner ⟨7507,by decide⟩) 132 (⟨467714447,707788800,by decide,by decide⟩ : ℚ) (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7507_valid endpointValue7508_valid endpointPass7507_10
theorem atomReplay7507 : Numerics.SpanFeatureBounds (atomOwner ⟨7507,by decide⟩) (atomSpan ⟨7507,by decide⟩) (atomLeft ⟨7507,by decide⟩) (atomRight ⟨7507,by decide⟩) := by
  have hs : atomSpan ⟨7507,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7507,by decide⟩ = (⟨467714447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7507,by decide⟩ = (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7507_0_0j0
  · exact n7507_0_0j1
  · exact n7507_0_0j2
  · exact n7507_0_0j3
  · exact n7507_0_0j4
  · exact n7507_0_0j5
  · exact n7507_0_0j6
  · exact n7507_0_0j7
  · exact n7507_0_0j8
  · exact n7507_0_0j9
  · exact n7507_0_0j10
private theorem n7508_0_0j0 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t0
private theorem n7508_0_0j1 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t1
private theorem n7508_0_0j2 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t2
private theorem n7508_0_0j3 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t3
private theorem n7508_0_0j5 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t5
private theorem n7508_0_0j6 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7508_0_0v (fun _ => activeSpan132) n7508_0_0t6
private theorem n7508_0_0j7 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t7
private theorem n7508_0_0j8 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t8
private theorem n7508_0_0j9 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7508_0_0v (by simp) n7508_0_0t9
private theorem n7508_0_0j4 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7508_valid endpointValue7509_valid endpointPass7508_4
private theorem n7508_0_0j10 : SpanFeatureComponent (atomOwner ⟨7508,by decide⟩) 132 (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) (⟨138585183,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7508_valid endpointValue7509_valid endpointPass7508_10
theorem atomReplay7508 : Numerics.SpanFeatureBounds (atomOwner ⟨7508,by decide⟩) (atomSpan ⟨7508,by decide⟩) (atomLeft ⟨7508,by decide⟩) (atomRight ⟨7508,by decide⟩) := by
  have hs : atomSpan ⟨7508,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7508,by decide⟩ = (⟨29934061507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7508,by decide⟩ = (⟨138585183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7508_0_0j0
  · exact n7508_0_0j1
  · exact n7508_0_0j2
  · exact n7508_0_0j3
  · exact n7508_0_0j4
  · exact n7508_0_0j5
  · exact n7508_0_0j6
  · exact n7508_0_0j7
  · exact n7508_0_0j8
  · exact n7508_0_0j9
  · exact n7508_0_0j10
private theorem n7509_0_0j0 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t0
private theorem n7509_0_0j1 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t1
private theorem n7509_0_0j2 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t2
private theorem n7509_0_0j3 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t3
private theorem n7509_0_0j5 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t5
private theorem n7509_0_0j6 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7509_0_0v (fun _ => activeSpan132) n7509_0_0t6
private theorem n7509_0_0j7 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t7
private theorem n7509_0_0j8 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t8
private theorem n7509_0_0j9 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7509_0_0v (by simp) n7509_0_0t9
private theorem n7509_0_0j4 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7509_valid endpointValue7510_valid endpointPass7509_4
private theorem n7509_0_0j10 : SpanFeatureComponent (atomOwner ⟨7509,by decide⟩) 132 (⟨138585183,209715200,by decide,by decide⟩ : ℚ) (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7509_valid endpointValue7510_valid endpointPass7509_10
theorem atomReplay7509 : Numerics.SpanFeatureBounds (atomOwner ⟨7509,by decide⟩) (atomSpan ⟨7509,by decide⟩) (atomLeft ⟨7509,by decide⟩) (atomRight ⟨7509,by decide⟩) := by
  have hs : atomSpan ⟨7509,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7509,by decide⟩ = (⟨138585183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7509,by decide⟩ = (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7509_0_0j0
  · exact n7509_0_0j1
  · exact n7509_0_0j2
  · exact n7509_0_0j3
  · exact n7509_0_0j4
  · exact n7509_0_0j5
  · exact n7509_0_0j6
  · exact n7509_0_0j7
  · exact n7509_0_0j8
  · exact n7509_0_0j9
  · exact n7509_0_0j10
private theorem n7510_0_0j0 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t0
private theorem n7510_0_0j1 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t1
private theorem n7510_0_0j2 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t2
private theorem n7510_0_0j3 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t3
private theorem n7510_0_0j5 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t5
private theorem n7510_0_0j6 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7510_0_0v (fun _ => activeSpan132) n7510_0_0t6
private theorem n7510_0_0j7 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t7
private theorem n7510_0_0j8 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t8
private theorem n7510_0_0j9 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7510_0_0v (by simp) n7510_0_0t9
private theorem n7510_0_0j4 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7510_valid endpointValue7511_valid endpointPass7510_4
private theorem n7510_0_0j10 : SpanFeatureComponent (atomOwner ⟨7510,by decide⟩) 132 (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) (⟨58466951,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7510_valid endpointValue7511_valid endpointPass7510_10
theorem atomReplay7510 : Numerics.SpanFeatureBounds (atomOwner ⟨7510,by decide⟩) (atomSpan ⟨7510,by decide⟩) (atomLeft ⟨7510,by decide⟩) (atomRight ⟨7510,by decide⟩) := by
  have hs : atomSpan ⟨7510,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7510,by decide⟩ = (⟨5986947733,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7510,by decide⟩ = (⟨58466951,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7510_0_0j0
  · exact n7510_0_0j1
  · exact n7510_0_0j2
  · exact n7510_0_0j3
  · exact n7510_0_0j4
  · exact n7510_0_0j5
  · exact n7510_0_0j6
  · exact n7510_0_0j7
  · exact n7510_0_0j8
  · exact n7510_0_0j9
  · exact n7510_0_0j10
private theorem n7511_0_0j0 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t0
private theorem n7511_0_0j1 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t1
private theorem n7511_0_0j2 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t2
private theorem n7511_0_0j3 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t3
private theorem n7511_0_0j5 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t5
private theorem n7511_0_0j6 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7511_0_0v (fun _ => activeSpan132) n7511_0_0t6
private theorem n7511_0_0j7 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t7
private theorem n7511_0_0j8 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t8
private theorem n7511_0_0j9 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7511_0_0v (by simp) n7511_0_0t9
private theorem n7511_0_0j4 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7511_valid endpointValue7512_valid endpointPass7511_4
private theorem n7511_0_0j10 : SpanFeatureComponent (atomOwner ⟨7511,by decide⟩) 132 (⟨58466951,88473600,by decide,by decide⟩ : ℚ) (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7511_valid endpointValue7512_valid endpointPass7511_10
theorem atomReplay7511 : Numerics.SpanFeatureBounds (atomOwner ⟨7511,by decide⟩) (atomSpan ⟨7511,by decide⟩) (atomLeft ⟨7511,by decide⟩) (atomRight ⟨7511,by decide⟩) := by
  have hs : atomSpan ⟨7511,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7511,by decide⟩ = (⟨58466951,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7511,by decide⟩ = (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7511_0_0j0
  · exact n7511_0_0j1
  · exact n7511_0_0j2
  · exact n7511_0_0j3
  · exact n7511_0_0j4
  · exact n7511_0_0j5
  · exact n7511_0_0j6
  · exact n7511_0_0j7
  · exact n7511_0_0j8
  · exact n7511_0_0j9
  · exact n7511_0_0j10
private theorem n7512_0_0j0 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t0
private theorem n7512_0_0j1 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t1
private theorem n7512_0_0j2 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t2
private theorem n7512_0_0j3 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t3
private theorem n7512_0_0j5 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t5
private theorem n7512_0_0j6 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7512_0_0v (fun _ => activeSpan132) n7512_0_0t6
private theorem n7512_0_0j7 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t7
private theorem n7512_0_0j8 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t8
private theorem n7512_0_0j9 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7512_0_0v (by simp) n7512_0_0t9
private theorem n7512_0_0j4 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7512_valid endpointValue7513_valid endpointPass7512_4
private theorem n7512_0_0j10 : SpanFeatureComponent (atomOwner ⟨7512,by decide⟩) 132 (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7512_valid endpointValue7513_valid endpointPass7512_10
theorem atomReplay7512 : Numerics.SpanFeatureBounds (atomOwner ⟨7512,by decide⟩) (atomSpan ⟨7512,by decide⟩) (atomLeft ⟨7512,by decide⟩) (atomRight ⟨7512,by decide⟩) := by
  have hs : atomSpan ⟨7512,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7512,by decide⟩ = (⟨1108719269,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7512,by decide⟩ = (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7512_0_0j0
  · exact n7512_0_0j1
  · exact n7512_0_0j2
  · exact n7512_0_0j3
  · exact n7512_0_0j4
  · exact n7512_0_0j5
  · exact n7512_0_0j6
  · exact n7512_0_0j7
  · exact n7512_0_0j8
  · exact n7512_0_0j9
  · exact n7512_0_0j10
private theorem n7513_0_0j0 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t0
private theorem n7513_0_0j1 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t1
private theorem n7513_0_0j2 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t2
private theorem n7513_0_0j3 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t3
private theorem n7513_0_0j5 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t5
private theorem n7513_0_0j6 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7513_0_0v (fun _ => activeSpan132) n7513_0_0t6
private theorem n7513_0_0j7 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t7
private theorem n7513_0_0j8 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t8
private theorem n7513_0_0j9 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7513_0_0v (by simp) n7513_0_0t9
private theorem n7513_0_0j4 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7513_valid endpointValue7514_valid endpointPass7513_4
private theorem n7513_0_0j10 : SpanFeatureComponent (atomOwner ⟨7513,by decide⟩) 132 (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7513_valid endpointValue7514_valid endpointPass7513_10
theorem atomReplay7513 : Numerics.SpanFeatureBounds (atomOwner ⟨7513,by decide⟩) (atomSpan ⟨7513,by decide⟩) (atomLeft ⟨7513,by decide⟩) (atomRight ⟨7513,by decide⟩) := by
  have hs : atomSpan ⟨7513,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7513,by decide⟩ = (⟨3741970339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7513,by decide⟩ = (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7513_0_0j0
  · exact n7513_0_0j1
  · exact n7513_0_0j2
  · exact n7513_0_0j3
  · exact n7513_0_0j4
  · exact n7513_0_0j5
  · exact n7513_0_0j6
  · exact n7513_0_0j7
  · exact n7513_0_0j8
  · exact n7513_0_0j9
  · exact n7513_0_0j10
private theorem n7514_0_0j0 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t0
private theorem n7514_0_0j1 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t1
private theorem n7514_0_0j2 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t2
private theorem n7514_0_0j3 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t3
private theorem n7514_0_0j5 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t5
private theorem n7514_0_0j6 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7514_0_0v (fun _ => activeSpan132) n7514_0_0t6
private theorem n7514_0_0j7 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t7
private theorem n7514_0_0j8 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t8
private theorem n7514_0_0j9 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7514_0_0v (by simp) n7514_0_0t9
private theorem n7514_0_0j4 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7514_valid endpointValue7515_valid endpointPass7514_4
private theorem n7514_0_0j10 : SpanFeatureComponent (atomOwner ⟨7514,by decide⟩) 132 (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) (⟨3464867,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7514_valid endpointValue7515_valid endpointPass7514_10
theorem atomReplay7514 : Numerics.SpanFeatureBounds (atomOwner ⟨7514,by decide⟩) (atomSpan ⟨7514,by decide⟩) (atomLeft ⟨7514,by decide⟩) (atomRight ⟨7514,by decide⟩) := by
  have hs : atomSpan ⟨7514,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7514,by decide⟩ = (⟨29936106253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7514,by decide⟩ = (⟨3464867,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7514_0_0j0
  · exact n7514_0_0j1
  · exact n7514_0_0j2
  · exact n7514_0_0j3
  · exact n7514_0_0j4
  · exact n7514_0_0j5
  · exact n7514_0_0j6
  · exact n7514_0_0j7
  · exact n7514_0_0j8
  · exact n7514_0_0j9
  · exact n7514_0_0j10
private theorem n7515_0_0j0 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t0
private theorem n7515_0_0j1 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t1
private theorem n7515_0_0j2 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t2
private theorem n7515_0_0j3 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t3
private theorem n7515_0_0j5 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t5
private theorem n7515_0_0j6 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7515_0_0v (fun _ => activeSpan132) n7515_0_0t6
private theorem n7515_0_0j7 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t7
private theorem n7515_0_0j8 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t8
private theorem n7515_0_0j9 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7515_0_0v (by simp) n7515_0_0t9
private theorem n7515_0_0j4 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7515_valid endpointValue7516_valid endpointPass7515_4
private theorem n7515_0_0j10 : SpanFeatureComponent (atomOwner ⟨7515,by decide⟩) 132 (⟨3464867,5242880,by decide,by decide⟩ : ℚ) (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7515_valid endpointValue7516_valid endpointPass7515_10
theorem atomReplay7515 : Numerics.SpanFeatureBounds (atomOwner ⟨7515,by decide⟩) (atomSpan ⟨7515,by decide⟩) (atomLeft ⟨7515,by decide⟩) (atomRight ⟨7515,by decide⟩) := by
  have hs : atomSpan ⟨7515,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7515,by decide⟩ = (⟨3464867,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7515,by decide⟩ = (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7515_0_0j0
  · exact n7515_0_0j1
  · exact n7515_0_0j2
  · exact n7515_0_0j3
  · exact n7515_0_0j4
  · exact n7515_0_0j5
  · exact n7515_0_0j6
  · exact n7515_0_0j7
  · exact n7515_0_0j8
  · exact n7515_0_0j9
  · exact n7515_0_0j10
private theorem n7516_0_0j0 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t0
private theorem n7516_0_0j1 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t1
private theorem n7516_0_0j2 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t2
private theorem n7516_0_0j3 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t3
private theorem n7516_0_0j5 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t5
private theorem n7516_0_0j6 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7516_0_0v (fun _ => activeSpan132) n7516_0_0t6
private theorem n7516_0_0j7 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t7
private theorem n7516_0_0j8 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t8
private theorem n7516_0_0j9 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7516_0_0v (by simp) n7516_0_0t9
private theorem n7516_0_0j4 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7516_valid endpointValue7517_valid endpointPass7516_4
private theorem n7516_0_0j10 : SpanFeatureComponent (atomOwner ⟨7516,by decide⟩) 132 (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7516_valid endpointValue7517_valid endpointPass7516_10
theorem atomReplay7516 : Numerics.SpanFeatureBounds (atomOwner ⟨7516,by decide⟩) (atomSpan ⟨7516,by decide⟩) (atomLeft ⟨7516,by decide⟩) (atomRight ⟨7516,by decide⟩) := by
  have hs : atomSpan ⟨7516,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7516,by decide⟩ = (⟨29936796587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7516,by decide⟩ = (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7516_0_0j0
  · exact n7516_0_0j1
  · exact n7516_0_0j2
  · exact n7516_0_0j3
  · exact n7516_0_0j4
  · exact n7516_0_0j5
  · exact n7516_0_0j6
  · exact n7516_0_0j7
  · exact n7516_0_0j8
  · exact n7516_0_0j9
  · exact n7516_0_0j10
private theorem n7517_0_0j0 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t0
private theorem n7517_0_0j1 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t1
private theorem n7517_0_0j2 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t2
private theorem n7517_0_0j3 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t3
private theorem n7517_0_0j5 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t5
private theorem n7517_0_0j6 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7517_0_0v (fun _ => activeSpan132) n7517_0_0t6
private theorem n7517_0_0j7 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t7
private theorem n7517_0_0j8 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t8
private theorem n7517_0_0j9 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7517_0_0v (by simp) n7517_0_0t9
private theorem n7517_0_0j4 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7517_valid endpointValue7518_valid endpointPass7517_4
private theorem n7517_0_0j10 : SpanFeatureComponent (atomOwner ⟨7517,by decide⟩) 132 (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7517_valid endpointValue7518_valid endpointPass7517_10
theorem atomReplay7517 : Numerics.SpanFeatureBounds (atomOwner ⟨7517,by decide⟩) (atomSpan ⟨7517,by decide⟩) (atomLeft ⟨7517,by decide⟩) (atomRight ⟨7517,by decide⟩) := by
  have hs : atomSpan ⟨7517,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7517,by decide⟩ = (⟨3742142921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7517,by decide⟩ = (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7517_0_0j0
  · exact n7517_0_0j1
  · exact n7517_0_0j2
  · exact n7517_0_0j3
  · exact n7517_0_0j4
  · exact n7517_0_0j5
  · exact n7517_0_0j6
  · exact n7517_0_0j7
  · exact n7517_0_0j8
  · exact n7517_0_0j9
  · exact n7517_0_0j10
private theorem n7518_0_0j0 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t0
private theorem n7518_0_0j1 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t1
private theorem n7518_0_0j2 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t2
private theorem n7518_0_0j3 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t3
private theorem n7518_0_0j5 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t5
private theorem n7518_0_0j6 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7518_0_0v (fun _ => activeSpan132) n7518_0_0t6
private theorem n7518_0_0j7 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t7
private theorem n7518_0_0j8 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t8
private theorem n7518_0_0j9 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7518_0_0v (by simp) n7518_0_0t9
private theorem n7518_0_0j4 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7518_valid endpointValue7519_valid endpointPass7518_4
private theorem n7518_0_0j10 : SpanFeatureComponent (atomOwner ⟨7518,by decide⟩) 132 (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) (⟨7309043,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7518_valid endpointValue7519_valid endpointPass7518_10
theorem atomReplay7518 : Numerics.SpanFeatureBounds (atomOwner ⟨7518,by decide⟩) (atomSpan ⟨7518,by decide⟩) (atomLeft ⟨7518,by decide⟩) (atomRight ⟨7518,by decide⟩) := by
  have hs : atomSpan ⟨7518,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7518,by decide⟩ = (⟨1108795971,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7518,by decide⟩ = (⟨7309043,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7518_0_0j0
  · exact n7518_0_0j1
  · exact n7518_0_0j2
  · exact n7518_0_0j3
  · exact n7518_0_0j4
  · exact n7518_0_0j5
  · exact n7518_0_0j6
  · exact n7518_0_0j7
  · exact n7518_0_0j8
  · exact n7518_0_0j9
  · exact n7518_0_0j10
private theorem n7519_0_0j0 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t0
private theorem n7519_0_0j1 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t1
private theorem n7519_0_0j2 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t2
private theorem n7519_0_0j3 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t3
private theorem n7519_0_0j5 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t5
private theorem n7519_0_0j6 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7519_0_0v (fun _ => activeSpan132) n7519_0_0t6
private theorem n7519_0_0j7 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t7
private theorem n7519_0_0j8 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t8
private theorem n7519_0_0j9 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7519_0_0v (by simp) n7519_0_0t9
private theorem n7519_0_0j4 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7519_valid endpointValue7520_valid endpointPass7519_4
private theorem n7519_0_0j10 : SpanFeatureComponent (atomOwner ⟨7519,by decide⟩) 132 (⟨7309043,11059200,by decide,by decide⟩ : ℚ) (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7519_valid endpointValue7520_valid endpointPass7519_10
theorem atomReplay7519 : Numerics.SpanFeatureBounds (atomOwner ⟨7519,by decide⟩) (atomSpan ⟨7519,by decide⟩) (atomLeft ⟨7519,by decide⟩) (atomRight ⟨7519,by decide⟩) := by
  have hs : atomSpan ⟨7519,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7519,by decide⟩ = (⟨7309043,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7519,by decide⟩ = (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7519_0_0j0
  · exact n7519_0_0j1
  · exact n7519_0_0j2
  · exact n7519_0_0j3
  · exact n7519_0_0j4
  · exact n7519_0_0j5
  · exact n7519_0_0j6
  · exact n7519_0_0j7
  · exact n7519_0_0j8
  · exact n7519_0_0j9
  · exact n7519_0_0j10

theorem replayPart234 : CoversIndices AtomReplayed 7488 7520 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7488 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7488
  · intro h
    exact atomReplay7489
  · intro h
    exact atomReplay7490
  · intro h
    exact atomReplay7491
  · intro h
    exact atomReplay7492
  · intro h
    exact atomReplay7493
  · intro h
    exact atomReplay7494
  · intro h
    exact atomReplay7495
  · intro h
    exact atomReplay7496
  · intro h
    exact atomReplay7497
  · intro h
    exact atomReplay7498
  · intro h
    exact atomReplay7499
  · intro h
    exact atomReplay7500
  · intro h
    exact atomReplay7501
  · intro h
    exact atomReplay7502
  · intro h
    exact atomReplay7503
  · intro h
    exact atomReplay7504
  · intro h
    exact atomReplay7505
  · intro h
    exact atomReplay7506
  · intro h
    exact atomReplay7507
  · intro h
    exact atomReplay7508
  · intro h
    exact atomReplay7509
  · intro h
    exact atomReplay7510
  · intro h
    exact atomReplay7511
  · intro h
    exact atomReplay7512
  · intro h
    exact atomReplay7513
  · intro h
    exact atomReplay7514
  · intro h
    exact atomReplay7515
  · intro h
    exact atomReplay7516
  · intro h
    exact atomReplay7517
  · intro h
    exact atomReplay7518
  · intro h
    exact atomReplay7519
end Frankl.CertificateFeature
