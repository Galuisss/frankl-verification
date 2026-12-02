import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part236
import Frankl.CertificateFeatureReplay.Part234
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7552_0_0j0 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t0
private theorem n7552_0_0j1 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t1
private theorem n7552_0_0j2 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t2
private theorem n7552_0_0j3 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t3
private theorem n7552_0_0j5 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t5
private theorem n7552_0_0j6 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7552_0_0v (fun _ => activeSpan132) n7552_0_0t6
private theorem n7552_0_0j7 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t7
private theorem n7552_0_0j8 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t8
private theorem n7552_0_0j9 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7552_0_0v (by simp) n7552_0_0t9
private theorem n7552_0_0j4 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7552_valid endpointValue7553_valid endpointPass7552_4
private theorem n7552_0_0j10 : SpanFeatureComponent (atomOwner ⟨7552,by decide⟩) 132 (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7552_valid endpointValue7553_valid endpointPass7552_10
theorem atomReplay7552 : Numerics.SpanFeatureBounds (atomOwner ⟨7552,by decide⟩) (atomSpan ⟨7552,by decide⟩) (atomLeft ⟨7552,by decide⟩) (atomRight ⟨7552,by decide⟩) := by
  have hs : atomSpan ⟨7552,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7552,by decide⟩ = (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7552,by decide⟩ = (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7552_0_0j0
  · exact n7552_0_0j1
  · exact n7552_0_0j2
  · exact n7552_0_0j3
  · exact n7552_0_0j4
  · exact n7552_0_0j5
  · exact n7552_0_0j6
  · exact n7552_0_0j7
  · exact n7552_0_0j8
  · exact n7552_0_0j9
  · exact n7552_0_0j10
private theorem n7553_0_0j0 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t0
private theorem n7553_0_0j1 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t1
private theorem n7553_0_0j2 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t2
private theorem n7553_0_0j3 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t3
private theorem n7553_0_0j5 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t5
private theorem n7553_0_0j6 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7553_0_0v (fun _ => activeSpan132) n7553_0_0t6
private theorem n7553_0_0j7 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t7
private theorem n7553_0_0j8 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t8
private theorem n7553_0_0j9 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7553_0_0v (by simp) n7553_0_0t9
private theorem n7553_0_0j4 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7553_valid endpointValue7554_valid endpointPass7553_4
private theorem n7553_0_0j10 : SpanFeatureComponent (atomOwner ⟨7553,by decide⟩) 132 (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7553_valid endpointValue7554_valid endpointPass7553_10
theorem atomReplay7553 : Numerics.SpanFeatureBounds (atomOwner ⟨7553,by decide⟩) (atomSpan ⟨7553,by decide⟩) (atomLeft ⟨7553,by decide⟩) (atomRight ⟨7553,by decide⟩) := by
  have hs : atomSpan ⟨7553,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7553,by decide⟩ = (⟨3743786519,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7553,by decide⟩ = (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7553_0_0j0
  · exact n7553_0_0j1
  · exact n7553_0_0j2
  · exact n7553_0_0j3
  · exact n7553_0_0j4
  · exact n7553_0_0j5
  · exact n7553_0_0j6
  · exact n7553_0_0j7
  · exact n7553_0_0j8
  · exact n7553_0_0j9
  · exact n7553_0_0j10
private theorem n7554_0_0j0 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t0
private theorem n7554_0_0j1 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t1
private theorem n7554_0_0j2 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t2
private theorem n7554_0_0j3 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t3
private theorem n7554_0_0j5 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t5
private theorem n7554_0_0j6 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7554_0_0v (fun _ => activeSpan132) n7554_0_0t6
private theorem n7554_0_0j7 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t7
private theorem n7554_0_0j8 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t8
private theorem n7554_0_0j9 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7554_0_0v (by simp) n7554_0_0t9
private theorem n7554_0_0j4 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7554_valid endpointValue7555_valid endpointPass7554_4
private theorem n7554_0_0j10 : SpanFeatureComponent (atomOwner ⟨7554,by decide⟩) 132 (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) (⟨18719411,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7554_valid endpointValue7555_valid endpointPass7554_10
theorem atomReplay7554 : Numerics.SpanFeatureBounds (atomOwner ⟨7554,by decide⟩) (atomSpan ⟨7554,by decide⟩) (atomLeft ⟨7554,by decide⟩) (atomRight ⟨7554,by decide⟩) := by
  have hs : atomSpan ⟨7554,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7554,by decide⟩ = (⟨1109284239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7554,by decide⟩ = (⟨18719411,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7554_0_0j0
  · exact n7554_0_0j1
  · exact n7554_0_0j2
  · exact n7554_0_0j3
  · exact n7554_0_0j4
  · exact n7554_0_0j5
  · exact n7554_0_0j6
  · exact n7554_0_0j7
  · exact n7554_0_0j8
  · exact n7554_0_0j9
  · exact n7554_0_0j10
private theorem n7555_0_0j0 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t0
private theorem n7555_0_0j1 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t1
private theorem n7555_0_0j2 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t2
private theorem n7555_0_0j3 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t3
private theorem n7555_0_0j5 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t5
private theorem n7555_0_0j6 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7555_0_0v (fun _ => activeSpan132) n7555_0_0t6
private theorem n7555_0_0j7 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t7
private theorem n7555_0_0j8 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t8
private theorem n7555_0_0j9 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7555_0_0v (by simp) n7555_0_0t9
private theorem n7555_0_0j4 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7555_valid endpointValue7556_valid endpointPass7555_4
private theorem n7555_0_0j10 : SpanFeatureComponent (atomOwner ⟨7555,by decide⟩) 132 (⟨18719411,28311552,by decide,by decide⟩ : ℚ) (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7555_valid endpointValue7556_valid endpointPass7555_10
theorem atomReplay7555 : Numerics.SpanFeatureBounds (atomOwner ⟨7555,by decide⟩) (atomSpan ⟨7555,by decide⟩) (atomLeft ⟨7555,by decide⟩) (atomRight ⟨7555,by decide⟩) := by
  have hs : atomSpan ⟨7555,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7555,by decide⟩ = (⟨18719411,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7555,by decide⟩ = (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7555_0_0j0
  · exact n7555_0_0j1
  · exact n7555_0_0j2
  · exact n7555_0_0j3
  · exact n7555_0_0j4
  · exact n7555_0_0j5
  · exact n7555_0_0j6
  · exact n7555_0_0j7
  · exact n7555_0_0j8
  · exact n7555_0_0j9
  · exact n7555_0_0j10
private theorem n7556_0_0j0 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t0
private theorem n7556_0_0j1 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t1
private theorem n7556_0_0j2 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t2
private theorem n7556_0_0j3 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t3
private theorem n7556_0_0j5 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t5
private theorem n7556_0_0j6 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7556_0_0v (fun _ => activeSpan132) n7556_0_0t6
private theorem n7556_0_0j7 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t7
private theorem n7556_0_0j8 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t8
private theorem n7556_0_0j9 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7556_0_0v (by simp) n7556_0_0t9
private theorem n7556_0_0j4 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7556_valid endpointValue7557_valid endpointPass7556_4
private theorem n7556_0_0j10 : SpanFeatureComponent (atomOwner ⟨7556,by decide⟩) 132 (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) (⟨138665863,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7556_valid endpointValue7557_valid endpointPass7556_10
theorem atomReplay7556 : Numerics.SpanFeatureBounds (atomOwner ⟨7556,by decide⟩) (atomSpan ⟨7556,by decide⟩) (atomLeft ⟨7556,by decide⟩) (atomRight ⟨7556,by decide⟩) := by
  have hs : atomSpan ⟨7556,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7556,by decide⟩ = (⟨29951441587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7556,by decide⟩ = (⟨138665863,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7556_0_0j0
  · exact n7556_0_0j1
  · exact n7556_0_0j2
  · exact n7556_0_0j3
  · exact n7556_0_0j4
  · exact n7556_0_0j5
  · exact n7556_0_0j6
  · exact n7556_0_0j7
  · exact n7556_0_0j8
  · exact n7556_0_0j9
  · exact n7556_0_0j10
private theorem n7557_0_0j0 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t0
private theorem n7557_0_0j1 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t1
private theorem n7557_0_0j2 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t2
private theorem n7557_0_0j3 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t3
private theorem n7557_0_0j5 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t5
private theorem n7557_0_0j6 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7557_0_0v (fun _ => activeSpan132) n7557_0_0t6
private theorem n7557_0_0j7 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t7
private theorem n7557_0_0j8 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t8
private theorem n7557_0_0j9 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7557_0_0v (by simp) n7557_0_0t9
private theorem n7557_0_0j4 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7557_valid endpointValue7558_valid endpointPass7557_4
private theorem n7557_0_0j10 : SpanFeatureComponent (atomOwner ⟨7557,by decide⟩) 132 (⟨138665863,209715200,by decide,by decide⟩ : ℚ) (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7557_valid endpointValue7558_valid endpointPass7557_10
theorem atomReplay7557 : Numerics.SpanFeatureBounds (atomOwner ⟨7557,by decide⟩) (atomSpan ⟨7557,by decide⟩) (atomLeft ⟨7557,by decide⟩) (atomRight ⟨7557,by decide⟩) := by
  have hs : atomSpan ⟨7557,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7557,by decide⟩ = (⟨138665863,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7557,by decide⟩ = (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7557_0_0j0
  · exact n7557_0_0j1
  · exact n7557_0_0j2
  · exact n7557_0_0j3
  · exact n7557_0_0j4
  · exact n7557_0_0j5
  · exact n7557_0_0j6
  · exact n7557_0_0j7
  · exact n7557_0_0j8
  · exact n7557_0_0j9
  · exact n7557_0_0j10
private theorem n7558_0_0j0 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t0
private theorem n7558_0_0j1 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t1
private theorem n7558_0_0j2 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t2
private theorem n7558_0_0j3 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t3
private theorem n7558_0_0j5 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t5
private theorem n7558_0_0j6 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7558_0_0v (fun _ => activeSpan132) n7558_0_0t6
private theorem n7558_0_0j7 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t7
private theorem n7558_0_0j8 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t8
private theorem n7558_0_0j9 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7558_0_0v (by simp) n7558_0_0t9
private theorem n7558_0_0j4 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7558_valid endpointValue7559_valid endpointPass7558_4
private theorem n7558_0_0j10 : SpanFeatureComponent (atomOwner ⟨7558,by decide⟩) 132 (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) (⟨58501169,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7558_valid endpointValue7559_valid endpointPass7558_10
theorem atomReplay7558 : Numerics.SpanFeatureBounds (atomOwner ⟨7558,by decide⟩) (atomSpan ⟨7558,by decide⟩) (atomLeft ⟨7558,by decide⟩) (atomRight ⟨7558,by decide⟩) := by
  have hs : atomSpan ⟨7558,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7558,by decide⟩ = (⟨29952212057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7558,by decide⟩ = (⟨58501169,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7558_0_0j0
  · exact n7558_0_0j1
  · exact n7558_0_0j2
  · exact n7558_0_0j3
  · exact n7558_0_0j4
  · exact n7558_0_0j5
  · exact n7558_0_0j6
  · exact n7558_0_0j7
  · exact n7558_0_0j8
  · exact n7558_0_0j9
  · exact n7558_0_0j10
private theorem n7559_0_0j0 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t0
private theorem n7559_0_0j1 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t1
private theorem n7559_0_0j2 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t2
private theorem n7559_0_0j3 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t3
private theorem n7559_0_0j5 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t5
private theorem n7559_0_0j6 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7559_0_0v (fun _ => activeSpan132) n7559_0_0t6
private theorem n7559_0_0j7 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t7
private theorem n7559_0_0j8 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t8
private theorem n7559_0_0j9 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7559_0_0v (by simp) n7559_0_0t9
private theorem n7559_0_0j4 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7559_valid endpointValue7560_valid endpointPass7559_4
private theorem n7559_0_0j10 : SpanFeatureComponent (atomOwner ⟨7559,by decide⟩) 132 (⟨58501169,88473600,by decide,by decide⟩ : ℚ) (⟨221873969,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7559_valid endpointValue7560_valid endpointPass7559_10
theorem atomReplay7559 : Numerics.SpanFeatureBounds (atomOwner ⟨7559,by decide⟩) (atomSpan ⟨7559,by decide⟩) (atomLeft ⟨7559,by decide⟩) (atomRight ⟨7559,by decide⟩) := by
  have hs : atomSpan ⟨7559,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7559,by decide⟩ = (⟨58501169,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7559,by decide⟩ = (⟨221873969,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7559_0_0j0
  · exact n7559_0_0j1
  · exact n7559_0_0j2
  · exact n7559_0_0j3
  · exact n7559_0_0j4
  · exact n7559_0_0j5
  · exact n7559_0_0j6
  · exact n7559_0_0j7
  · exact n7559_0_0j8
  · exact n7559_0_0j9
  · exact n7559_0_0j10
private theorem n7560_0_0j0 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t0
private theorem n7560_0_0j1 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t1
private theorem n7560_0_0j2 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t2
private theorem n7560_0_0j3 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t3
private theorem n7560_0_0j5 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t5
private theorem n7560_0_0j6 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7560_0_0v (fun _ => activeSpan132) n7560_0_0t6
private theorem n7560_0_0j7 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t7
private theorem n7560_0_0j8 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t8
private theorem n7560_0_0j9 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7560_0_0v (by simp) n7560_0_0t9
private theorem n7560_0_0j4 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7560_valid endpointValue7561_valid endpointPass7560_4
private theorem n7560_0_0j10 : SpanFeatureComponent (atomOwner ⟨7560,by decide⟩) 132 (⟨221873969,335544320,by decide,by decide⟩ : ℚ) (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7560_valid endpointValue7561_valid endpointPass7560_10
theorem atomReplay7560 : Numerics.SpanFeatureBounds (atomOwner ⟨7560,by decide⟩) (atomSpan ⟨7560,by decide⟩) (atomLeft ⟨7560,by decide⟩) (atomRight ⟨7560,by decide⟩) := by
  have hs : atomSpan ⟨7560,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7560,by decide⟩ = (⟨221873969,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7560,by decide⟩ = (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7560_0_0j0
  · exact n7560_0_0j1
  · exact n7560_0_0j2
  · exact n7560_0_0j3
  · exact n7560_0_0j4
  · exact n7560_0_0j5
  · exact n7560_0_0j6
  · exact n7560_0_0j7
  · exact n7560_0_0j8
  · exact n7560_0_0j9
  · exact n7560_0_0j10
private theorem n7561_0_0j0 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t0
private theorem n7561_0_0j1 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t1
private theorem n7561_0_0j2 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t2
private theorem n7561_0_0j3 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t3
private theorem n7561_0_0j5 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t5
private theorem n7561_0_0j6 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7561_0_0v (fun _ => activeSpan132) n7561_0_0t6
private theorem n7561_0_0j7 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t7
private theorem n7561_0_0j8 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t8
private theorem n7561_0_0j9 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7561_0_0v (by simp) n7561_0_0t9
private theorem n7561_0_0j4 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7561_valid endpointValue7562_valid endpointPass7561_4
private theorem n7561_0_0j10 : SpanFeatureComponent (atomOwner ⟨7561,by decide⟩) 132 (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7561_valid endpointValue7562_valid endpointPass7561_10
theorem atomReplay7561 : Numerics.SpanFeatureBounds (atomOwner ⟨7561,by decide⟩) (atomSpan ⟨7561,by decide⟩) (atomLeft ⟨7561,by decide⟩) (atomRight ⟨7561,by decide⟩) := by
  have hs : atomSpan ⟨7561,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7561,by decide⟩ = (⟨3744171739,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7561,by decide⟩ = (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7561_0_0j0
  · exact n7561_0_0j1
  · exact n7561_0_0j2
  · exact n7561_0_0j3
  · exact n7561_0_0j4
  · exact n7561_0_0j5
  · exact n7561_0_0j6
  · exact n7561_0_0j7
  · exact n7561_0_0j8
  · exact n7561_0_0j9
  · exact n7561_0_0j10
private theorem n7562_0_0j0 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t0
private theorem n7562_0_0j1 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t1
private theorem n7562_0_0j2 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t2
private theorem n7562_0_0j3 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t3
private theorem n7562_0_0j5 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t5
private theorem n7562_0_0j6 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7562_0_0v (fun _ => activeSpan132) n7562_0_0t6
private theorem n7562_0_0j7 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t7
private theorem n7562_0_0j8 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t8
private theorem n7562_0_0j9 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7562_0_0v (by simp) n7562_0_0t9
private theorem n7562_0_0j4 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7562_valid endpointValue7563_valid endpointPass7562_4
private theorem n7562_0_0j10 : SpanFeatureComponent (atomOwner ⟨7562,by decide⟩) 132 (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) (⟨17334579,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7562_valid endpointValue7563_valid endpointPass7562_10
theorem atomReplay7562 : Numerics.SpanFeatureBounds (atomOwner ⟨7562,by decide⟩) (atomSpan ⟨7562,by decide⟩) (atomLeft ⟨7562,by decide⟩) (atomRight ⟨7562,by decide⟩) := by
  have hs : atomSpan ⟨7562,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7562,by decide⟩ = (⟨29953762813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7562,by decide⟩ = (⟨17334579,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7562_0_0j0
  · exact n7562_0_0j1
  · exact n7562_0_0j2
  · exact n7562_0_0j3
  · exact n7562_0_0j4
  · exact n7562_0_0j5
  · exact n7562_0_0j6
  · exact n7562_0_0j7
  · exact n7562_0_0j8
  · exact n7562_0_0j9
  · exact n7562_0_0j10
private theorem n7563_0_0j0 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t0
private theorem n7563_0_0j1 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t1
private theorem n7563_0_0j2 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t2
private theorem n7563_0_0j3 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t3
private theorem n7563_0_0j5 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t5
private theorem n7563_0_0j6 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7563_0_0v (fun _ => activeSpan132) n7563_0_0t6
private theorem n7563_0_0j7 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t7
private theorem n7563_0_0j8 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t8
private theorem n7563_0_0j9 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7563_0_0v (by simp) n7563_0_0t9
private theorem n7563_0_0j4 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7563_valid endpointValue7564_valid endpointPass7563_4
private theorem n7563_0_0j10 : SpanFeatureComponent (atomOwner ⟨7563,by decide⟩) 132 (⟨17334579,26214400,by decide,by decide⟩ : ℚ) (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7563_valid endpointValue7564_valid endpointPass7563_10
theorem atomReplay7563 : Numerics.SpanFeatureBounds (atomOwner ⟨7563,by decide⟩) (atomSpan ⟨7563,by decide⟩) (atomLeft ⟨7563,by decide⟩) (atomRight ⟨7563,by decide⟩) := by
  have hs : atomSpan ⟨7563,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7563,by decide⟩ = (⟨17334579,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7563,by decide⟩ = (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7563_0_0j0
  · exact n7563_0_0j1
  · exact n7563_0_0j2
  · exact n7563_0_0j3
  · exact n7563_0_0j4
  · exact n7563_0_0j5
  · exact n7563_0_0j6
  · exact n7563_0_0j7
  · exact n7563_0_0j8
  · exact n7563_0_0j9
  · exact n7563_0_0j10
private theorem n7564_0_0j0 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t0
private theorem n7564_0_0j1 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t1
private theorem n7564_0_0j2 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t2
private theorem n7564_0_0j3 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t3
private theorem n7564_0_0j5 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t5
private theorem n7564_0_0j6 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7564_0_0v (fun _ => activeSpan132) n7564_0_0t6
private theorem n7564_0_0j7 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t7
private theorem n7564_0_0j8 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t8
private theorem n7564_0_0j9 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7564_0_0v (by simp) n7564_0_0t9
private theorem n7564_0_0j4 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7564_valid endpointValue7565_valid endpointPass7564_4
private theorem n7564_0_0j10 : SpanFeatureComponent (atomOwner ⟨7564,by decide⟩) 132 (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7564_valid endpointValue7565_valid endpointPass7564_10
theorem atomReplay7564 : Numerics.SpanFeatureBounds (atomOwner ⟨7564,by decide⟩) (atomSpan ⟨7564,by decide⟩) (atomLeft ⟨7564,by decide⟩) (atomRight ⟨7564,by decide⟩) := by
  have hs : atomSpan ⟨7564,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7564,by decide⟩ = (⟨29954543003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7564,by decide⟩ = (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7564_0_0j0
  · exact n7564_0_0j1
  · exact n7564_0_0j2
  · exact n7564_0_0j3
  · exact n7564_0_0j4
  · exact n7564_0_0j5
  · exact n7564_0_0j6
  · exact n7564_0_0j7
  · exact n7564_0_0j8
  · exact n7564_0_0j9
  · exact n7564_0_0j10
private theorem n7565_0_0j0 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t0
private theorem n7565_0_0j1 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t1
private theorem n7565_0_0j2 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t2
private theorem n7565_0_0j3 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t3
private theorem n7565_0_0j5 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t5
private theorem n7565_0_0j6 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7565_0_0v (fun _ => activeSpan132) n7565_0_0t6
private theorem n7565_0_0j7 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t7
private theorem n7565_0_0j8 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t8
private theorem n7565_0_0j9 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7565_0_0v (by simp) n7565_0_0t9
private theorem n7565_0_0j4 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7565_valid endpointValue7566_valid endpointPass7565_4
private theorem n7565_0_0j10 : SpanFeatureComponent (atomOwner ⟨7565,by decide⟩) 132 (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7565_valid endpointValue7566_valid endpointPass7565_10
theorem atomReplay7565 : Numerics.SpanFeatureBounds (atomOwner ⟨7565,by decide⟩) (atomSpan ⟨7565,by decide⟩) (atomLeft ⟨7565,by decide⟩) (atomRight ⟨7565,by decide⟩) := by
  have hs : atomSpan ⟨7565,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7565,by decide⟩ = (⟨748873357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7565,by decide⟩ = (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7565_0_0j0
  · exact n7565_0_0j1
  · exact n7565_0_0j2
  · exact n7565_0_0j3
  · exact n7565_0_0j4
  · exact n7565_0_0j5
  · exact n7565_0_0j6
  · exact n7565_0_0j7
  · exact n7565_0_0j8
  · exact n7565_0_0j9
  · exact n7565_0_0j10
private theorem n7566_0_0j0 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t0
private theorem n7566_0_0j1 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t1
private theorem n7566_0_0j2 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t2
private theorem n7566_0_0j3 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t3
private theorem n7566_0_0j5 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t5
private theorem n7566_0_0j6 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7566_0_0v (fun _ => activeSpan132) n7566_0_0t6
private theorem n7566_0_0j7 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t7
private theorem n7566_0_0j8 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t8
private theorem n7566_0_0j9 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7566_0_0v (by simp) n7566_0_0t9
private theorem n7566_0_0j4 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7566_valid endpointValue7567_valid endpointPass7566_4
private theorem n7566_0_0j10 : SpanFeatureComponent (atomOwner ⟨7566,by decide⟩) 132 (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) (⟨3571,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7566_valid endpointValue7567_valid endpointPass7566_10
theorem atomReplay7566 : Numerics.SpanFeatureBounds (atomOwner ⟨7566,by decide⟩) (atomSpan ⟨7566,by decide⟩) (atomLeft ⟨7566,by decide⟩) (atomRight ⟨7566,by decide⟩) := by
  have hs : atomSpan ⟨7566,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7566,by decide⟩ = (⟨1109456531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7566,by decide⟩ = (⟨3571,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7566_0_0j0
  · exact n7566_0_0j1
  · exact n7566_0_0j2
  · exact n7566_0_0j3
  · exact n7566_0_0j4
  · exact n7566_0_0j5
  · exact n7566_0_0j6
  · exact n7566_0_0j7
  · exact n7566_0_0j8
  · exact n7566_0_0j9
  · exact n7566_0_0j10
private theorem n7567_0_0j0 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t0
private theorem n7567_0_0j1 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t1
private theorem n7567_0_0j2 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t2
private theorem n7567_0_0j3 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t3
private theorem n7567_0_0j5 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t5
private theorem n7567_0_0j6 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7567_0_0v (fun _ => activeSpan132) n7567_0_0t6
private theorem n7567_0_0j7 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t7
private theorem n7567_0_0j8 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t8
private theorem n7567_0_0j9 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7567_0_0v (by simp) n7567_0_0t9
private theorem n7567_0_0j4 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7567_valid endpointValue7568_valid endpointPass7567_4
private theorem n7567_0_0j10 : SpanFeatureComponent (atomOwner ⟨7567,by decide⟩) 132 (⟨3571,5400,by decide,by decide⟩ : ℚ) (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7567_valid endpointValue7568_valid endpointPass7567_10
theorem atomReplay7567 : Numerics.SpanFeatureBounds (atomOwner ⟨7567,by decide⟩) (atomSpan ⟨7567,by decide⟩) (atomLeft ⟨7567,by decide⟩) (atomRight ⟨7567,by decide⟩) := by
  have hs : atomSpan ⟨7567,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7567,by decide⟩ = (⟨3571,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7567,by decide⟩ = (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7567_0_0j0
  · exact n7567_0_0j1
  · exact n7567_0_0j2
  · exact n7567_0_0j3
  · exact n7567_0_0j4
  · exact n7567_0_0j5
  · exact n7567_0_0j6
  · exact n7567_0_0j7
  · exact n7567_0_0j8
  · exact n7567_0_0j9
  · exact n7567_0_0j10
private theorem n7568_0_0j0 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t0
private theorem n7568_0_0j1 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t1
private theorem n7568_0_0j2 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t2
private theorem n7568_0_0j3 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t3
private theorem n7568_0_0j5 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t5
private theorem n7568_0_0j6 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7568_0_0v (fun _ => activeSpan132) n7568_0_0t6
private theorem n7568_0_0j7 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t7
private theorem n7568_0_0j8 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t8
private theorem n7568_0_0j9 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7568_0_0v (by simp) n7568_0_0t9
private theorem n7568_0_0j4 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7568_valid endpointValue7569_valid endpointPass7568_4
private theorem n7568_0_0j10 : SpanFeatureComponent (atomOwner ⟨7568,by decide⟩) 132 (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) (⟨138687533,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7568_valid endpointValue7569_valid endpointPass7568_10
theorem atomReplay7568 : Numerics.SpanFeatureBounds (atomOwner ⟨7568,by decide⟩) (atomSpan ⟨7568,by decide⟩) (atomLeft ⟨7568,by decide⟩) (atomRight ⟨7568,by decide⟩) := by
  have hs : atomSpan ⟨7568,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7568,by decide⟩ = (⟨29956112767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7568,by decide⟩ = (⟨138687533,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7568_0_0j0
  · exact n7568_0_0j1
  · exact n7568_0_0j2
  · exact n7568_0_0j3
  · exact n7568_0_0j4
  · exact n7568_0_0j5
  · exact n7568_0_0j6
  · exact n7568_0_0j7
  · exact n7568_0_0j8
  · exact n7568_0_0j9
  · exact n7568_0_0j10
private theorem n7569_0_0j0 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t0
private theorem n7569_0_0j1 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t1
private theorem n7569_0_0j2 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t2
private theorem n7569_0_0j3 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t3
private theorem n7569_0_0j5 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t5
private theorem n7569_0_0j6 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7569_0_0v (fun _ => activeSpan132) n7569_0_0t6
private theorem n7569_0_0j7 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t7
private theorem n7569_0_0j8 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t8
private theorem n7569_0_0j9 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7569_0_0v (by simp) n7569_0_0t9
private theorem n7569_0_0j4 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7569_valid endpointValue7570_valid endpointPass7569_4
private theorem n7569_0_0j10 : SpanFeatureComponent (atomOwner ⟨7569,by decide⟩) 132 (⟨138687533,209715200,by decide,by decide⟩ : ℚ) (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7569_valid endpointValue7570_valid endpointPass7569_10
theorem atomReplay7569 : Numerics.SpanFeatureBounds (atomOwner ⟨7569,by decide⟩) (atomSpan ⟨7569,by decide⟩) (atomLeft ⟨7569,by decide⟩) (atomRight ⟨7569,by decide⟩) := by
  have hs : atomSpan ⟨7569,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7569,by decide⟩ = (⟨138687533,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7569,by decide⟩ = (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7569_0_0j0
  · exact n7569_0_0j1
  · exact n7569_0_0j2
  · exact n7569_0_0j3
  · exact n7569_0_0j4
  · exact n7569_0_0j5
  · exact n7569_0_0j6
  · exact n7569_0_0j7
  · exact n7569_0_0j8
  · exact n7569_0_0j9
  · exact n7569_0_0j10
private theorem n7570_0_0j0 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t0
private theorem n7570_0_0j1 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t1
private theorem n7570_0_0j2 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t2
private theorem n7570_0_0j3 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t3
private theorem n7570_0_0j5 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t5
private theorem n7570_0_0j6 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7570_0_0v (fun _ => activeSpan132) n7570_0_0t6
private theorem n7570_0_0j7 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t7
private theorem n7570_0_0j8 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t8
private theorem n7570_0_0j9 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7570_0_0v (by simp) n7570_0_0t9
private theorem n7570_0_0j4 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7570_valid endpointValue7571_valid endpointPass7570_4
private theorem n7570_0_0j10 : SpanFeatureComponent (atomOwner ⟨7570,by decide⟩) 132 (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) (⟨468082783,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7570_valid endpointValue7571_valid endpointPass7570_10
theorem atomReplay7570 : Numerics.SpanFeatureBounds (atomOwner ⟨7570,by decide⟩) (atomSpan ⟨7570,by decide⟩) (atomLeft ⟨7570,by decide⟩) (atomRight ⟨7570,by decide⟩) := by
  have hs : atomSpan ⟨7570,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7570,by decide⟩ = (⟨5991380449,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7570,by decide⟩ = (⟨468082783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7570_0_0j0
  · exact n7570_0_0j1
  · exact n7570_0_0j2
  · exact n7570_0_0j3
  · exact n7570_0_0j4
  · exact n7570_0_0j5
  · exact n7570_0_0j6
  · exact n7570_0_0j7
  · exact n7570_0_0j8
  · exact n7570_0_0j9
  · exact n7570_0_0j10
private theorem n7571_0_0j0 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t0
private theorem n7571_0_0j1 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t1
private theorem n7571_0_0j2 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t2
private theorem n7571_0_0j3 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t3
private theorem n7571_0_0j5 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t5
private theorem n7571_0_0j6 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7571_0_0v (fun _ => activeSpan132) n7571_0_0t6
private theorem n7571_0_0j7 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t7
private theorem n7571_0_0j8 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t8
private theorem n7571_0_0j9 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7571_0_0v (by simp) n7571_0_0t9
private theorem n7571_0_0j4 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7571_valid endpointValue7572_valid endpointPass7571_4
private theorem n7571_0_0j10 : SpanFeatureComponent (atomOwner ⟨7571,by decide⟩) 132 (⟨468082783,707788800,by decide,by decide⟩ : ℚ) (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7571_valid endpointValue7572_valid endpointPass7571_10
theorem atomReplay7571 : Numerics.SpanFeatureBounds (atomOwner ⟨7571,by decide⟩) (atomSpan ⟨7571,by decide⟩) (atomLeft ⟨7571,by decide⟩) (atomRight ⟨7571,by decide⟩) := by
  have hs : atomSpan ⟨7571,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7571,by decide⟩ = (⟨468082783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7571,by decide⟩ = (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7571_0_0j0
  · exact n7571_0_0j1
  · exact n7571_0_0j2
  · exact n7571_0_0j3
  · exact n7571_0_0j4
  · exact n7571_0_0j5
  · exact n7571_0_0j6
  · exact n7571_0_0j7
  · exact n7571_0_0j8
  · exact n7571_0_0j9
  · exact n7571_0_0j10
private theorem n7572_0_0j0 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t0
private theorem n7572_0_0j1 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t1
private theorem n7572_0_0j2 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t2
private theorem n7572_0_0j3 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t3
private theorem n7572_0_0j5 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t5
private theorem n7572_0_0j6 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7572_0_0v (fun _ => activeSpan132) n7572_0_0t6
private theorem n7572_0_0j7 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t7
private theorem n7572_0_0j8 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t8
private theorem n7572_0_0j9 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7572_0_0v (by simp) n7572_0_0t9
private theorem n7572_0_0j4 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7572_valid endpointValue7573_valid endpointPass7572_4
private theorem n7572_0_0j10 : SpanFeatureComponent (atomOwner ⟨7572,by decide⟩) 132 (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7572_valid endpointValue7573_valid endpointPass7572_10
theorem atomReplay7572 : Numerics.SpanFeatureBounds (atomOwner ⟨7572,by decide⟩) (atomSpan ⟨7572,by decide⟩) (atomLeft ⟨7572,by decide⟩) (atomRight ⟨7572,by decide⟩) := by
  have hs : atomSpan ⟨7572,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7572,by decide⟩ = (⟨1109544249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7572,by decide⟩ = (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7572_0_0j0
  · exact n7572_0_0j1
  · exact n7572_0_0j2
  · exact n7572_0_0j3
  · exact n7572_0_0j4
  · exact n7572_0_0j5
  · exact n7572_0_0j6
  · exact n7572_0_0j7
  · exact n7572_0_0j8
  · exact n7572_0_0j9
  · exact n7572_0_0j10
private theorem n7573_0_0j0 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t0
private theorem n7573_0_0j1 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t1
private theorem n7573_0_0j2 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t2
private theorem n7573_0_0j3 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t3
private theorem n7573_0_0j5 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t5
private theorem n7573_0_0j6 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7573_0_0v (fun _ => activeSpan132) n7573_0_0t6
private theorem n7573_0_0j7 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t7
private theorem n7573_0_0j8 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t8
private theorem n7573_0_0j9 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7573_0_0v (by simp) n7573_0_0t9
private theorem n7573_0_0j4 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7573_valid endpointValue7574_valid endpointPass7573_4
private theorem n7573_0_0j10 : SpanFeatureComponent (atomOwner ⟨7573,by decide⟩) 132 (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7573_valid endpointValue7574_valid endpointPass7573_10
theorem atomReplay7573 : Numerics.SpanFeatureBounds (atomOwner ⟨7573,by decide⟩) (atomSpan ⟨7573,by decide⟩) (atomLeft ⟨7573,by decide⟩) (atomRight ⟨7573,by decide⟩) := by
  have hs : atomSpan ⟨7573,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7573,by decide⟩ = (⟨3744761509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7573,by decide⟩ = (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7573_0_0j0
  · exact n7573_0_0j1
  · exact n7573_0_0j2
  · exact n7573_0_0j3
  · exact n7573_0_0j4
  · exact n7573_0_0j5
  · exact n7573_0_0j6
  · exact n7573_0_0j7
  · exact n7573_0_0j8
  · exact n7573_0_0j9
  · exact n7573_0_0j10
private theorem n7574_0_0j0 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t0
private theorem n7574_0_0j1 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t1
private theorem n7574_0_0j2 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t2
private theorem n7574_0_0j3 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t3
private theorem n7574_0_0j5 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t5
private theorem n7574_0_0j6 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7574_0_0v (fun _ => activeSpan132) n7574_0_0t6
private theorem n7574_0_0j7 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t7
private theorem n7574_0_0j8 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t8
private theorem n7574_0_0j9 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7574_0_0v (by simp) n7574_0_0t9
private theorem n7574_0_0j4 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7574_valid endpointValue7575_valid endpointPass7574_4
private theorem n7574_0_0j10 : SpanFeatureComponent (atomOwner ⟨7574,by decide⟩) 132 (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) (⟨433433,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7574_valid endpointValue7575_valid endpointPass7574_10
theorem atomReplay7574 : Numerics.SpanFeatureBounds (atomOwner ⟨7574,by decide⟩) (atomSpan ⟨7574,by decide⟩) (atomLeft ⟨7574,by decide⟩) (atomRight ⟨7574,by decide⟩) := by
  have hs : atomSpan ⟨7574,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7574,by decide⟩ = (⟨29958490153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7574,by decide⟩ = (⟨433433,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7574_0_0j0
  · exact n7574_0_0j1
  · exact n7574_0_0j2
  · exact n7574_0_0j3
  · exact n7574_0_0j4
  · exact n7574_0_0j5
  · exact n7574_0_0j6
  · exact n7574_0_0j7
  · exact n7574_0_0j8
  · exact n7574_0_0j9
  · exact n7574_0_0j10
private theorem n7575_0_0j0 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t0
private theorem n7575_0_0j1 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t1
private theorem n7575_0_0j2 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t2
private theorem n7575_0_0j3 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t3
private theorem n7575_0_0j5 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t5
private theorem n7575_0_0j6 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7575_0_0v (fun _ => activeSpan132) n7575_0_0t6
private theorem n7575_0_0j7 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t7
private theorem n7575_0_0j8 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t8
private theorem n7575_0_0j9 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7575_0_0v (by simp) n7575_0_0t9
private theorem n7575_0_0j4 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7575_valid endpointValue7576_valid endpointPass7575_4
private theorem n7575_0_0j10 : SpanFeatureComponent (atomOwner ⟨7575,by decide⟩) 132 (⟨433433,655360,by decide,by decide⟩ : ℚ) (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7575_valid endpointValue7576_valid endpointPass7575_10
theorem atomReplay7575 : Numerics.SpanFeatureBounds (atomOwner ⟨7575,by decide⟩) (atomSpan ⟨7575,by decide⟩) (atomLeft ⟨7575,by decide⟩) (atomRight ⟨7575,by decide⟩) := by
  have hs : atomSpan ⟨7575,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7575,by decide⟩ = (⟨433433,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7575,by decide⟩ = (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7575_0_0j0
  · exact n7575_0_0j1
  · exact n7575_0_0j2
  · exact n7575_0_0j3
  · exact n7575_0_0j4
  · exact n7575_0_0j5
  · exact n7575_0_0j6
  · exact n7575_0_0j7
  · exact n7575_0_0j8
  · exact n7575_0_0j9
  · exact n7575_0_0j10
private theorem n7576_0_0j0 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t0
private theorem n7576_0_0j1 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t1
private theorem n7576_0_0j2 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t2
private theorem n7576_0_0j3 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t3
private theorem n7576_0_0j5 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t5
private theorem n7576_0_0j6 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7576_0_0v (fun _ => activeSpan132) n7576_0_0t6
private theorem n7576_0_0j7 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t7
private theorem n7576_0_0j8 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t8
private theorem n7576_0_0j9 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7576_0_0v (by simp) n7576_0_0t9
private theorem n7576_0_0j4 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7576_valid endpointValue7577_valid endpointPass7576_4
private theorem n7576_0_0j10 : SpanFeatureComponent (atomOwner ⟨7576,by decide⟩) 132 (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7576_valid endpointValue7577_valid endpointPass7576_10
theorem atomReplay7576 : Numerics.SpanFeatureBounds (atomOwner ⟨7576,by decide⟩) (atomSpan ⟨7576,by decide⟩) (atomLeft ⟨7576,by decide⟩) (atomRight ⟨7576,by decide⟩) := by
  have hs : atomSpan ⟨7576,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7576,by decide⟩ = (⟨29959288487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7576,by decide⟩ = (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7576_0_0j0
  · exact n7576_0_0j1
  · exact n7576_0_0j2
  · exact n7576_0_0j3
  · exact n7576_0_0j4
  · exact n7576_0_0j5
  · exact n7576_0_0j6
  · exact n7576_0_0j7
  · exact n7576_0_0j8
  · exact n7576_0_0j9
  · exact n7576_0_0j10
private theorem n7577_0_0j0 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t0
private theorem n7577_0_0j1 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t1
private theorem n7577_0_0j2 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t2
private theorem n7577_0_0j3 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t3
private theorem n7577_0_0j5 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t5
private theorem n7577_0_0j6 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7577_0_0v (fun _ => activeSpan132) n7577_0_0t6
private theorem n7577_0_0j7 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t7
private theorem n7577_0_0j8 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t8
private theorem n7577_0_0j9 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7577_0_0v (by simp) n7577_0_0t9
private theorem n7577_0_0j4 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7577_valid endpointValue7578_valid endpointPass7577_4
private theorem n7577_0_0j10 : SpanFeatureComponent (atomOwner ⟨7577,by decide⟩) 132 (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7577_valid endpointValue7578_valid endpointPass7577_10
theorem atomReplay7577 : Numerics.SpanFeatureBounds (atomOwner ⟨7577,by decide⟩) (atomSpan ⟨7577,by decide⟩) (atomLeft ⟨7577,by decide⟩) (atomRight ⟨7577,by decide⟩) := by
  have hs : atomSpan ⟨7577,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7577,by decide⟩ = (⟨3744961091,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7577,by decide⟩ = (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7577_0_0j0
  · exact n7577_0_0j1
  · exact n7577_0_0j2
  · exact n7577_0_0j3
  · exact n7577_0_0j4
  · exact n7577_0_0j5
  · exact n7577_0_0j6
  · exact n7577_0_0j7
  · exact n7577_0_0j8
  · exact n7577_0_0j9
  · exact n7577_0_0j10
private theorem n7578_0_0j0 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t0
private theorem n7578_0_0j1 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t1
private theorem n7578_0_0j2 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t2
private theorem n7578_0_0j3 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t3
private theorem n7578_0_0j5 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t5
private theorem n7578_0_0j6 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7578_0_0v (fun _ => activeSpan132) n7578_0_0t6
private theorem n7578_0_0j7 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t7
private theorem n7578_0_0j8 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t8
private theorem n7578_0_0j9 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7578_0_0v (by simp) n7578_0_0t9
private theorem n7578_0_0j4 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7578_valid endpointValue7579_valid endpointPass7578_4
private theorem n7578_0_0j10 : SpanFeatureComponent (atomOwner ⟨7578,by decide⟩) 132 (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) (⟨468132677,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7578_valid endpointValue7579_valid endpointPass7578_10
theorem atomReplay7578 : Numerics.SpanFeatureBounds (atomOwner ⟨7578,by decide⟩) (atomSpan ⟨7578,by decide⟩) (atomLeft ⟨7578,by decide⟩) (atomRight ⟨7578,by decide⟩) := by
  have hs : atomSpan ⟨7578,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7578,by decide⟩ = (⟨1109632951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7578,by decide⟩ = (⟨468132677,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7578_0_0j0
  · exact n7578_0_0j1
  · exact n7578_0_0j2
  · exact n7578_0_0j3
  · exact n7578_0_0j4
  · exact n7578_0_0j5
  · exact n7578_0_0j6
  · exact n7578_0_0j7
  · exact n7578_0_0j8
  · exact n7578_0_0j9
  · exact n7578_0_0j10
private theorem n7579_0_0j0 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t0
private theorem n7579_0_0j1 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t1
private theorem n7579_0_0j2 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t2
private theorem n7579_0_0j3 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t3
private theorem n7579_0_0j5 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t5
private theorem n7579_0_0j6 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7579_0_0v (fun _ => activeSpan132) n7579_0_0t6
private theorem n7579_0_0j7 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t7
private theorem n7579_0_0j8 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t8
private theorem n7579_0_0j9 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7579_0_0v (by simp) n7579_0_0t9
private theorem n7579_0_0j4 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7579_valid endpointValue7580_valid endpointPass7579_4
private theorem n7579_0_0j10 : SpanFeatureComponent (atomOwner ⟨7579,by decide⟩) 132 (⟨468132677,707788800,by decide,by decide⟩ : ℚ) (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7579_valid endpointValue7580_valid endpointPass7579_10
theorem atomReplay7579 : Numerics.SpanFeatureBounds (atomOwner ⟨7579,by decide⟩) (atomSpan ⟨7579,by decide⟩) (atomLeft ⟨7579,by decide⟩) (atomRight ⟨7579,by decide⟩) := by
  have hs : atomSpan ⟨7579,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7579,by decide⟩ = (⟨468132677,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7579,by decide⟩ = (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7579_0_0j0
  · exact n7579_0_0j1
  · exact n7579_0_0j2
  · exact n7579_0_0j3
  · exact n7579_0_0j4
  · exact n7579_0_0j5
  · exact n7579_0_0j6
  · exact n7579_0_0j7
  · exact n7579_0_0j8
  · exact n7579_0_0j9
  · exact n7579_0_0j10
private theorem n7580_0_0j0 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t0
private theorem n7580_0_0j1 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t1
private theorem n7580_0_0j2 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t2
private theorem n7580_0_0j3 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t3
private theorem n7580_0_0j5 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t5
private theorem n7580_0_0j6 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7580_0_0v (fun _ => activeSpan132) n7580_0_0t6
private theorem n7580_0_0j7 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t7
private theorem n7580_0_0j8 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t8
private theorem n7580_0_0j9 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7580_0_0v (by simp) n7580_0_0t9
private theorem n7580_0_0j4 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7580_valid endpointValue7581_valid endpointPass7580_4
private theorem n7580_0_0j10 : SpanFeatureComponent (atomOwner ⟨7580,by decide⟩) 132 (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) (⟨138709707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7580_valid endpointValue7581_valid endpointPass7580_10
theorem atomReplay7580 : Numerics.SpanFeatureBounds (atomOwner ⟨7580,by decide⟩) (atomSpan ⟨7580,by decide⟩) (atomLeft ⟨7580,by decide⟩) (atomRight ⟨7580,by decide⟩) := by
  have hs : atomSpan ⟨7580,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7580,by decide⟩ = (⟨1198435747,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7580,by decide⟩ = (⟨138709707,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7580_0_0j0
  · exact n7580_0_0j1
  · exact n7580_0_0j2
  · exact n7580_0_0j3
  · exact n7580_0_0j4
  · exact n7580_0_0j5
  · exact n7580_0_0j6
  · exact n7580_0_0j7
  · exact n7580_0_0j8
  · exact n7580_0_0j9
  · exact n7580_0_0j10
private theorem n7581_0_0j0 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t0
private theorem n7581_0_0j1 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t1
private theorem n7581_0_0j2 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t2
private theorem n7581_0_0j3 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t3
private theorem n7581_0_0j5 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t5
private theorem n7581_0_0j6 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7581_0_0v (fun _ => activeSpan132) n7581_0_0t6
private theorem n7581_0_0j7 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t7
private theorem n7581_0_0j8 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t8
private theorem n7581_0_0j9 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7581_0_0v (by simp) n7581_0_0t9
private theorem n7581_0_0j4 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7581_valid endpointValue7582_valid endpointPass7581_4
private theorem n7581_0_0j10 : SpanFeatureComponent (atomOwner ⟨7581,by decide⟩) 132 (⟨138709707,209715200,by decide,by decide⟩ : ℚ) (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7581_valid endpointValue7582_valid endpointPass7581_10
theorem atomReplay7581 : Numerics.SpanFeatureBounds (atomOwner ⟨7581,by decide⟩) (atomSpan ⟨7581,by decide⟩) (atomLeft ⟨7581,by decide⟩) (atomRight ⟨7581,by decide⟩) := by
  have hs : atomSpan ⟨7581,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7581,by decide⟩ = (⟨138709707,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7581,by decide⟩ = (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7581_0_0j0
  · exact n7581_0_0j1
  · exact n7581_0_0j2
  · exact n7581_0_0j3
  · exact n7581_0_0j4
  · exact n7581_0_0j5
  · exact n7581_0_0j6
  · exact n7581_0_0j7
  · exact n7581_0_0j8
  · exact n7581_0_0j9
  · exact n7581_0_0j10
private theorem n7582_0_0j0 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t0
private theorem n7582_0_0j1 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t1
private theorem n7582_0_0j2 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t2
private theorem n7582_0_0j3 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t3
private theorem n7582_0_0j5 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t5
private theorem n7582_0_0j6 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7582_0_0v (fun _ => activeSpan132) n7582_0_0t6
private theorem n7582_0_0j7 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t7
private theorem n7582_0_0j8 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t8
private theorem n7582_0_0j9 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7582_0_0v (by simp) n7582_0_0t9
private theorem n7582_0_0j4 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7582_valid endpointValue7583_valid endpointPass7582_4
private theorem n7582_0_0j10 : SpanFeatureComponent (atomOwner ⟨7582,by decide⟩) 132 (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) (⟨7314967,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7582_valid endpointValue7583_valid endpointPass7582_10
theorem atomReplay7582 : Numerics.SpanFeatureBounds (atomOwner ⟨7582,by decide⟩) (atomSpan ⟨7582,by decide⟩) (atomLeft ⟨7582,by decide⟩) (atomRight ⟨7582,by decide⟩) := by
  have hs : atomSpan ⟨7582,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7582,by decide⟩ = (⟨29961700433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7582,by decide⟩ = (⟨7314967,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7582_0_0j0
  · exact n7582_0_0j1
  · exact n7582_0_0j2
  · exact n7582_0_0j3
  · exact n7582_0_0j4
  · exact n7582_0_0j5
  · exact n7582_0_0j6
  · exact n7582_0_0j7
  · exact n7582_0_0j8
  · exact n7582_0_0j9
  · exact n7582_0_0j10
private theorem n7583_0_0j0 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t0
private theorem n7583_0_0j1 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t1
private theorem n7583_0_0j2 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t2
private theorem n7583_0_0j3 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t3
private theorem n7583_0_0j5 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t5
private theorem n7583_0_0j6 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7583_0_0v (fun _ => activeSpan132) n7583_0_0t6
private theorem n7583_0_0j7 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t7
private theorem n7583_0_0j8 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t8
private theorem n7583_0_0j9 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7583_0_0v (by simp) n7583_0_0t9
private theorem n7583_0_0j4 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7583_valid endpointValue7584_valid endpointPass7583_4
private theorem n7583_0_0j10 : SpanFeatureComponent (atomOwner ⟨7583,by decide⟩) 132 (⟨7314967,11059200,by decide,by decide⟩ : ℚ) (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7583_valid endpointValue7584_valid endpointPass7583_10
theorem atomReplay7583 : Numerics.SpanFeatureBounds (atomOwner ⟨7583,by decide⟩) (atomSpan ⟨7583,by decide⟩) (atomLeft ⟨7583,by decide⟩) (atomRight ⟨7583,by decide⟩) := by
  have hs : atomSpan ⟨7583,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7583,by decide⟩ = (⟨7314967,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7583,by decide⟩ = (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7583_0_0j0
  · exact n7583_0_0j1
  · exact n7583_0_0j2
  · exact n7583_0_0j3
  · exact n7583_0_0j4
  · exact n7583_0_0j5
  · exact n7583_0_0j6
  · exact n7583_0_0j7
  · exact n7583_0_0j8
  · exact n7583_0_0j9
  · exact n7583_0_0j10

theorem replayPart236 : CoversIndices AtomReplayed 7552 7584 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7552 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7552
  · intro h
    exact atomReplay7553
  · intro h
    exact atomReplay7554
  · intro h
    exact atomReplay7555
  · intro h
    exact atomReplay7556
  · intro h
    exact atomReplay7557
  · intro h
    exact atomReplay7558
  · intro h
    exact atomReplay7559
  · intro h
    exact atomReplay7560
  · intro h
    exact atomReplay7561
  · intro h
    exact atomReplay7562
  · intro h
    exact atomReplay7563
  · intro h
    exact atomReplay7564
  · intro h
    exact atomReplay7565
  · intro h
    exact atomReplay7566
  · intro h
    exact atomReplay7567
  · intro h
    exact atomReplay7568
  · intro h
    exact atomReplay7569
  · intro h
    exact atomReplay7570
  · intro h
    exact atomReplay7571
  · intro h
    exact atomReplay7572
  · intro h
    exact atomReplay7573
  · intro h
    exact atomReplay7574
  · intro h
    exact atomReplay7575
  · intro h
    exact atomReplay7576
  · intro h
    exact atomReplay7577
  · intro h
    exact atomReplay7578
  · intro h
    exact atomReplay7579
  · intro h
    exact atomReplay7580
  · intro h
    exact atomReplay7581
  · intro h
    exact atomReplay7582
  · intro h
    exact atomReplay7583
end Frankl.CertificateFeature
