import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part271
import Frankl.CertificateFeatureReplay.Part269
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8672_0_0j0 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t0
private theorem n8672_0_0j1 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t1
private theorem n8672_0_0j2 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t2
private theorem n8672_0_0j3 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t3
private theorem n8672_0_0j5 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t5
private theorem n8672_0_0j6 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8672_0_0v (fun _ => activeSpan134) n8672_0_0t6
private theorem n8672_0_0j7 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t7
private theorem n8672_0_0j8 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t8
private theorem n8672_0_0j9 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8672_0_0v (by simp) n8672_0_0t9
private theorem n8672_0_0j4 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8672_valid endpointValue8673_valid endpointPass8672_4
private theorem n8672_0_0j10 : SpanFeatureComponent (atomOwner ⟨8672,by decide⟩) 134 (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) (⟨474633703,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8672_valid endpointValue8673_valid endpointPass8672_10
theorem atomReplay8672 : Numerics.SpanFeatureBounds (atomOwner ⟨8672,by decide⟩) (atomSpan ⟨8672,by decide⟩) (atomLeft ⟨8672,by decide⟩) (atomRight ⟨8672,by decide⟩) := by
  have hs : atomSpan ⟨8672,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8672,by decide⟩ = (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8672,by decide⟩ = (⟨474633703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8672_0_0j0
  · exact n8672_0_0j1
  · exact n8672_0_0j2
  · exact n8672_0_0j3
  · exact n8672_0_0j4
  · exact n8672_0_0j5
  · exact n8672_0_0j6
  · exact n8672_0_0j7
  · exact n8672_0_0j8
  · exact n8672_0_0j9
  · exact n8672_0_0j10
private theorem n8673_0_0j0 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t0
private theorem n8673_0_0j1 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t1
private theorem n8673_0_0j2 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t2
private theorem n8673_0_0j3 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t3
private theorem n8673_0_0j5 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t5
private theorem n8673_0_0j6 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8673_0_0v (fun _ => activeSpan134) n8673_0_0t6
private theorem n8673_0_0j7 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t7
private theorem n8673_0_0j8 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t8
private theorem n8673_0_0j9 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8673_0_0v (by simp) n8673_0_0t9
private theorem n8673_0_0j4 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8673_valid endpointValue8674_valid endpointPass8673_4
private theorem n8673_0_0j10 : SpanFeatureComponent (atomOwner ⟨8673,by decide⟩) 134 (⟨474633703,707788800,by decide,by decide⟩ : ℚ) (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8673_valid endpointValue8674_valid endpointPass8673_10
theorem atomReplay8673 : Numerics.SpanFeatureBounds (atomOwner ⟨8673,by decide⟩) (atomSpan ⟨8673,by decide⟩) (atomLeft ⟨8673,by decide⟩) (atomRight ⟨8673,by decide⟩) := by
  have hs : atomSpan ⟨8673,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8673,by decide⟩ = (⟨474633703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8673,by decide⟩ = (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8673_0_0j0
  · exact n8673_0_0j1
  · exact n8673_0_0j2
  · exact n8673_0_0j3
  · exact n8673_0_0j4
  · exact n8673_0_0j5
  · exact n8673_0_0j6
  · exact n8673_0_0j7
  · exact n8673_0_0j8
  · exact n8673_0_0j9
  · exact n8673_0_0j10
private theorem n8674_0_0j0 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t0
private theorem n8674_0_0j1 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t1
private theorem n8674_0_0j2 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t2
private theorem n8674_0_0j3 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t3
private theorem n8674_0_0j5 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t5
private theorem n8674_0_0j6 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8674_0_0v (fun _ => activeSpan134) n8674_0_0t6
private theorem n8674_0_0j7 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t7
private theorem n8674_0_0j8 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t8
private theorem n8674_0_0j9 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8674_0_0v (by simp) n8674_0_0t9
private theorem n8674_0_0j4 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8674_valid endpointValue8675_valid endpointPass8674_4
private theorem n8674_0_0j10 : SpanFeatureComponent (atomOwner ⟨8674,by decide⟩) 134 (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8674_valid endpointValue8675_valid endpointPass8674_10
theorem atomReplay8674 : Numerics.SpanFeatureBounds (atomOwner ⟨8674,by decide⟩) (atomSpan ⟨8674,by decide⟩) (atomLeft ⟨8674,by decide⟩) (atomRight ⟨8674,by decide⟩) := by
  have hs : atomSpan ⟨8674,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8674,by decide⟩ = (⟨1125068697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8674,by decide⟩ = (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8674_0_0j0
  · exact n8674_0_0j1
  · exact n8674_0_0j2
  · exact n8674_0_0j3
  · exact n8674_0_0j4
  · exact n8674_0_0j5
  · exact n8674_0_0j6
  · exact n8674_0_0j7
  · exact n8674_0_0j8
  · exact n8674_0_0j9
  · exact n8674_0_0j10
private theorem n8675_0_0j0 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t0
private theorem n8675_0_0j1 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t1
private theorem n8675_0_0j2 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t2
private theorem n8675_0_0j3 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t3
private theorem n8675_0_0j5 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t5
private theorem n8675_0_0j6 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8675_0_0v (fun _ => activeSpan134) n8675_0_0t6
private theorem n8675_0_0j7 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t7
private theorem n8675_0_0j8 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t8
private theorem n8675_0_0j9 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8675_0_0v (by simp) n8675_0_0t9
private theorem n8675_0_0j4 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8675_valid endpointValue8676_valid endpointPass8675_4
private theorem n8675_0_0j10 : SpanFeatureComponent (atomOwner ⟨8675,by decide⟩) 134 (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8675_valid endpointValue8676_valid endpointPass8675_10
theorem atomReplay8675 : Numerics.SpanFeatureBounds (atomOwner ⟨8675,by decide⟩) (atomSpan ⟨8675,by decide⟩) (atomLeft ⟨8675,by decide⟩) (atomRight ⟨8675,by decide⟩) := by
  have hs : atomSpan ⟨8675,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8675,by decide⟩ = (⟨759428849,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8675,by decide⟩ = (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8675_0_0j0
  · exact n8675_0_0j1
  · exact n8675_0_0j2
  · exact n8675_0_0j3
  · exact n8675_0_0j4
  · exact n8675_0_0j5
  · exact n8675_0_0j6
  · exact n8675_0_0j7
  · exact n8675_0_0j8
  · exact n8675_0_0j9
  · exact n8675_0_0j10
private theorem n8676_0_0j0 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t0
private theorem n8676_0_0j1 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t1
private theorem n8676_0_0j2 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t2
private theorem n8676_0_0j3 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t3
private theorem n8676_0_0j5 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t5
private theorem n8676_0_0j6 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8676_0_0v (fun _ => activeSpan134) n8676_0_0t6
private theorem n8676_0_0j7 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t7
private theorem n8676_0_0j8 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t8
private theorem n8676_0_0j9 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8676_0_0v (by simp) n8676_0_0t9
private theorem n8676_0_0j4 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8676_valid endpointValue8677_valid endpointPass8676_4
private theorem n8676_0_0j10 : SpanFeatureComponent (atomOwner ⟨8676,by decide⟩) 134 (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) (⟨439493,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8676_valid endpointValue8677_valid endpointPass8676_10
theorem atomReplay8676 : Numerics.SpanFeatureBounds (atomOwner ⟨8676,by decide⟩) (atomSpan ⟨8676,by decide⟩) (atomLeft ⟨8676,by decide⟩) (atomRight ⟨8676,by decide⟩) := by
  have hs : atomSpan ⟨8676,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8676,by decide⟩ = (⟨30377454409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8676,by decide⟩ = (⟨439493,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8676_0_0j0
  · exact n8676_0_0j1
  · exact n8676_0_0j2
  · exact n8676_0_0j3
  · exact n8676_0_0j4
  · exact n8676_0_0j5
  · exact n8676_0_0j6
  · exact n8676_0_0j7
  · exact n8676_0_0j8
  · exact n8676_0_0j9
  · exact n8676_0_0j10
private theorem n8677_0_0j0 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t0
private theorem n8677_0_0j1 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t1
private theorem n8677_0_0j2 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t2
private theorem n8677_0_0j3 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t3
private theorem n8677_0_0j5 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t5
private theorem n8677_0_0j6 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8677_0_0v (fun _ => activeSpan134) n8677_0_0t6
private theorem n8677_0_0j7 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t7
private theorem n8677_0_0j8 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t8
private theorem n8677_0_0j9 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8677_0_0v (by simp) n8677_0_0t9
private theorem n8677_0_0j4 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8677_valid endpointValue8678_valid endpointPass8677_4
private theorem n8677_0_0j10 : SpanFeatureComponent (atomOwner ⟨8677,by decide⟩) 134 (⟨439493,655360,by decide,by decide⟩ : ℚ) (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8677_valid endpointValue8678_valid endpointPass8677_10
theorem atomReplay8677 : Numerics.SpanFeatureBounds (atomOwner ⟨8677,by decide⟩) (atomSpan ⟨8677,by decide⟩) (atomLeft ⟨8677,by decide⟩) (atomRight ⟨8677,by decide⟩) := by
  have hs : atomSpan ⟨8677,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8677,by decide⟩ = (⟨439493,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8677,by decide⟩ = (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8677_0_0j0
  · exact n8677_0_0j1
  · exact n8677_0_0j2
  · exact n8677_0_0j3
  · exact n8677_0_0j4
  · exact n8677_0_0j5
  · exact n8677_0_0j6
  · exact n8677_0_0j7
  · exact n8677_0_0j8
  · exact n8677_0_0j9
  · exact n8677_0_0j10
private theorem n8678_0_0j0 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t0
private theorem n8678_0_0j1 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t1
private theorem n8678_0_0j2 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t2
private theorem n8678_0_0j3 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t3
private theorem n8678_0_0j5 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t5
private theorem n8678_0_0j6 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8678_0_0v (fun _ => activeSpan134) n8678_0_0t6
private theorem n8678_0_0j7 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t7
private theorem n8678_0_0j8 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t8
private theorem n8678_0_0j9 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8678_0_0v (by simp) n8678_0_0t9
private theorem n8678_0_0j4 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8678_valid endpointValue8679_valid endpointPass8678_4
private theorem n8678_0_0j10 : SpanFeatureComponent (atomOwner ⟨8678,by decide⟩) 134 (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8678_valid endpointValue8679_valid endpointPass8678_10
theorem atomReplay8678 : Numerics.SpanFeatureBounds (atomOwner ⟨8678,by decide⟩) (atomSpan ⟨8678,by decide⟩) (atomLeft ⟨8678,by decide⟩) (atomRight ⟨8678,by decide⟩) := by
  have hs : atomSpan ⟨8678,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8678,by decide⟩ = (⟨30378059207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8678,by decide⟩ = (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8678_0_0j0
  · exact n8678_0_0j1
  · exact n8678_0_0j2
  · exact n8678_0_0j3
  · exact n8678_0_0j4
  · exact n8678_0_0j5
  · exact n8678_0_0j6
  · exact n8678_0_0j7
  · exact n8678_0_0j8
  · exact n8678_0_0j9
  · exact n8678_0_0j10
private theorem n8679_0_0j0 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t0
private theorem n8679_0_0j1 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t1
private theorem n8679_0_0j2 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t2
private theorem n8679_0_0j3 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t3
private theorem n8679_0_0j5 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t5
private theorem n8679_0_0j6 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8679_0_0v (fun _ => activeSpan134) n8679_0_0t6
private theorem n8679_0_0j7 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t7
private theorem n8679_0_0j8 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t8
private theorem n8679_0_0j9 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8679_0_0v (by simp) n8679_0_0t9
private theorem n8679_0_0j4 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8679_valid endpointValue8680_valid endpointPass8679_4
private theorem n8679_0_0j10 : SpanFeatureComponent (atomOwner ⟨8679,by decide⟩) 134 (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) (⟨225027179,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8679_valid endpointValue8680_valid endpointPass8679_10
theorem atomReplay8679 : Numerics.SpanFeatureBounds (atomOwner ⟨8679,by decide⟩) (atomSpan ⟨8679,by decide⟩) (atomLeft ⟨8679,by decide⟩) (atomRight ⟨8679,by decide⟩) := by
  have hs : atomSpan ⟨8679,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8679,by decide⟩ = (⟨3797295443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8679,by decide⟩ = (⟨225027179,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8679_0_0j0
  · exact n8679_0_0j1
  · exact n8679_0_0j2
  · exact n8679_0_0j3
  · exact n8679_0_0j4
  · exact n8679_0_0j5
  · exact n8679_0_0j6
  · exact n8679_0_0j7
  · exact n8679_0_0j8
  · exact n8679_0_0j9
  · exact n8679_0_0j10
private theorem n8680_0_0j0 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t0
private theorem n8680_0_0j1 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t1
private theorem n8680_0_0j2 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t2
private theorem n8680_0_0j3 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t3
private theorem n8680_0_0j5 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t5
private theorem n8680_0_0j6 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8680_0_0v (fun _ => activeSpan134) n8680_0_0t6
private theorem n8680_0_0j7 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t7
private theorem n8680_0_0j8 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t8
private theorem n8680_0_0j9 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8680_0_0v (by simp) n8680_0_0t9
private theorem n8680_0_0j4 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8680_valid endpointValue8681_valid endpointPass8680_4
private theorem n8680_0_0j10 : SpanFeatureComponent (atomOwner ⟨8680,by decide⟩) 134 (⟨225027179,335544320,by decide,by decide⟩ : ℚ) (⟨474671501,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8680_valid endpointValue8681_valid endpointPass8680_10
theorem atomReplay8680 : Numerics.SpanFeatureBounds (atomOwner ⟨8680,by decide⟩) (atomSpan ⟨8680,by decide⟩) (atomLeft ⟨8680,by decide⟩) (atomRight ⟨8680,by decide⟩) := by
  have hs : atomSpan ⟨8680,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8680,by decide⟩ = (⟨225027179,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8680,by decide⟩ = (⟨474671501,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8680_0_0j0
  · exact n8680_0_0j1
  · exact n8680_0_0j2
  · exact n8680_0_0j3
  · exact n8680_0_0j4
  · exact n8680_0_0j5
  · exact n8680_0_0j6
  · exact n8680_0_0j7
  · exact n8680_0_0j8
  · exact n8680_0_0j9
  · exact n8680_0_0j10
private theorem n8681_0_0j0 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t0
private theorem n8681_0_0j1 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t1
private theorem n8681_0_0j2 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t2
private theorem n8681_0_0j3 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t3
private theorem n8681_0_0j5 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t5
private theorem n8681_0_0j6 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8681_0_0v (fun _ => activeSpan134) n8681_0_0t6
private theorem n8681_0_0j7 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t7
private theorem n8681_0_0j8 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t8
private theorem n8681_0_0j9 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8681_0_0v (by simp) n8681_0_0t9
private theorem n8681_0_0j4 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8681_valid endpointValue8682_valid endpointPass8681_4
private theorem n8681_0_0j10 : SpanFeatureComponent (atomOwner ⟨8681,by decide⟩) 134 (⟨474671501,707788800,by decide,by decide⟩ : ℚ) (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8681_valid endpointValue8682_valid endpointPass8681_10
theorem atomReplay8681 : Numerics.SpanFeatureBounds (atomOwner ⟨8681,by decide⟩) (atomSpan ⟨8681,by decide⟩) (atomLeft ⟨8681,by decide⟩) (atomRight ⟨8681,by decide⟩) := by
  have hs : atomSpan ⟨8681,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8681,by decide⟩ = (⟨474671501,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8681,by decide⟩ = (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8681_0_0j0
  · exact n8681_0_0j1
  · exact n8681_0_0j2
  · exact n8681_0_0j3
  · exact n8681_0_0j4
  · exact n8681_0_0j5
  · exact n8681_0_0j6
  · exact n8681_0_0j7
  · exact n8681_0_0j8
  · exact n8681_0_0j9
  · exact n8681_0_0j10
private theorem n8682_0_0j0 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t0
private theorem n8682_0_0j1 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t1
private theorem n8682_0_0j2 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t2
private theorem n8682_0_0j3 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t3
private theorem n8682_0_0j5 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t5
private theorem n8682_0_0j6 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8682_0_0v (fun _ => activeSpan134) n8682_0_0t6
private theorem n8682_0_0j7 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t7
private theorem n8682_0_0j8 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t8
private theorem n8682_0_0j9 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8682_0_0v (by simp) n8682_0_0t9
private theorem n8682_0_0j4 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8682_valid endpointValue8683_valid endpointPass8682_4
private theorem n8682_0_0j10 : SpanFeatureComponent (atomOwner ⟨8682,by decide⟩) 134 (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) (⟨140646267,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8682_valid endpointValue8683_valid endpointPass8682_10
theorem atomReplay8682 : Numerics.SpanFeatureBounds (atomOwner ⟨8682,by decide⟩) (atomSpan ⟨8682,by decide⟩) (atomLeft ⟨8682,by decide⟩) (atomRight ⟨8682,by decide⟩) := by
  have hs : atomSpan ⟨8682,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8682,by decide⟩ = (⟨6075856847,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8682,by decide⟩ = (⟨140646267,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8682_0_0j0
  · exact n8682_0_0j1
  · exact n8682_0_0j2
  · exact n8682_0_0j3
  · exact n8682_0_0j4
  · exact n8682_0_0j5
  · exact n8682_0_0j6
  · exact n8682_0_0j7
  · exact n8682_0_0j8
  · exact n8682_0_0j9
  · exact n8682_0_0j10
private theorem n8683_0_0j0 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t0
private theorem n8683_0_0j1 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t1
private theorem n8683_0_0j2 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t2
private theorem n8683_0_0j3 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t3
private theorem n8683_0_0j5 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t5
private theorem n8683_0_0j6 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8683_0_0v (fun _ => activeSpan134) n8683_0_0t6
private theorem n8683_0_0j7 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t7
private theorem n8683_0_0j8 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t8
private theorem n8683_0_0j9 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8683_0_0v (by simp) n8683_0_0t9
private theorem n8683_0_0j4 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8683_valid endpointValue8684_valid endpointPass8683_4
private theorem n8683_0_0j10 : SpanFeatureComponent (atomOwner ⟨8683,by decide⟩) 134 (⟨140646267,209715200,by decide,by decide⟩ : ℚ) (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8683_valid endpointValue8684_valid endpointPass8683_10
theorem atomReplay8683 : Numerics.SpanFeatureBounds (atomOwner ⟨8683,by decide⟩) (atomSpan ⟨8683,by decide⟩) (atomLeft ⟨8683,by decide⟩) (atomRight ⟨8683,by decide⟩) := by
  have hs : atomSpan ⟨8683,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8683,by decide⟩ = (⟨140646267,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8683,by decide⟩ = (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8683_0_0j0
  · exact n8683_0_0j1
  · exact n8683_0_0j2
  · exact n8683_0_0j3
  · exact n8683_0_0j4
  · exact n8683_0_0j5
  · exact n8683_0_0j6
  · exact n8683_0_0j7
  · exact n8683_0_0j8
  · exact n8683_0_0j9
  · exact n8683_0_0j10
private theorem n8684_0_0j0 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t0
private theorem n8684_0_0j1 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t1
private theorem n8684_0_0j2 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t2
private theorem n8684_0_0j3 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t3
private theorem n8684_0_0j5 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t5
private theorem n8684_0_0j6 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8684_0_0v (fun _ => activeSpan134) n8684_0_0t6
private theorem n8684_0_0j7 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t7
private theorem n8684_0_0j8 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t8
private theorem n8684_0_0j9 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8684_0_0v (by simp) n8684_0_0t9
private theorem n8684_0_0j4 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8684_valid endpointValue8685_valid endpointPass8684_4
private theorem n8684_0_0j10 : SpanFeatureComponent (atomOwner ⟨8684,by decide⟩) 134 (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) (⟨1483409,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8684_valid endpointValue8685_valid endpointPass8684_10
theorem atomReplay8684 : Numerics.SpanFeatureBounds (atomOwner ⟨8684,by decide⟩) (atomSpan ⟨8684,by decide⟩) (atomLeft ⟨8684,by decide⟩) (atomRight ⟨8684,by decide⟩) := by
  have hs : atomSpan ⟨8684,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8684,by decide⟩ = (⟨30379904369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8684,by decide⟩ = (⟨1483409,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8684_0_0j0
  · exact n8684_0_0j1
  · exact n8684_0_0j2
  · exact n8684_0_0j3
  · exact n8684_0_0j4
  · exact n8684_0_0j5
  · exact n8684_0_0j6
  · exact n8684_0_0j7
  · exact n8684_0_0j8
  · exact n8684_0_0j9
  · exact n8684_0_0j10
private theorem n8685_0_0j0 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t0
private theorem n8685_0_0j1 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t1
private theorem n8685_0_0j2 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t2
private theorem n8685_0_0j3 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t3
private theorem n8685_0_0j5 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t5
private theorem n8685_0_0j6 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8685_0_0v (fun _ => activeSpan134) n8685_0_0t6
private theorem n8685_0_0j7 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t7
private theorem n8685_0_0j8 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t8
private theorem n8685_0_0j9 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8685_0_0v (by simp) n8685_0_0t9
private theorem n8685_0_0j4 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8685_valid endpointValue8686_valid endpointPass8685_4
private theorem n8685_0_0j10 : SpanFeatureComponent (atomOwner ⟨8685,by decide⟩) 134 (⟨1483409,2211840,by decide,by decide⟩ : ℚ) (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8685_valid endpointValue8686_valid endpointPass8685_10
theorem atomReplay8685 : Numerics.SpanFeatureBounds (atomOwner ⟨8685,by decide⟩) (atomSpan ⟨8685,by decide⟩) (atomLeft ⟨8685,by decide⟩) (atomRight ⟨8685,by decide⟩) := by
  have hs : atomSpan ⟨8685,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8685,by decide⟩ = (⟨1483409,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8685,by decide⟩ = (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8685_0_0j0
  · exact n8685_0_0j1
  · exact n8685_0_0j2
  · exact n8685_0_0j3
  · exact n8685_0_0j4
  · exact n8685_0_0j5
  · exact n8685_0_0j6
  · exact n8685_0_0j7
  · exact n8685_0_0j8
  · exact n8685_0_0j9
  · exact n8685_0_0j10
private theorem n8686_0_0j0 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t0
private theorem n8686_0_0j1 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t1
private theorem n8686_0_0j2 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t2
private theorem n8686_0_0j3 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t3
private theorem n8686_0_0j5 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t5
private theorem n8686_0_0j6 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8686_0_0v (fun _ => activeSpan134) n8686_0_0t6
private theorem n8686_0_0j7 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t7
private theorem n8686_0_0j8 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t8
private theorem n8686_0_0j9 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8686_0_0v (by simp) n8686_0_0t9
private theorem n8686_0_0j4 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8686_valid endpointValue8687_valid endpointPass8686_4
private theorem n8686_0_0j10 : SpanFeatureComponent (atomOwner ⟨8686,by decide⟩) 134 (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8686_valid endpointValue8687_valid endpointPass8686_10
theorem atomReplay8686 : Numerics.SpanFeatureBounds (atomOwner ⟨8686,by decide⟩) (atomSpan ⟨8686,by decide⟩) (atomLeft ⟨8686,by decide⟩) (atomRight ⟨8686,by decide⟩) := by
  have hs : atomSpan ⟨8686,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8686,by decide⟩ = (⟨1125204797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8686,by decide⟩ = (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8686_0_0j0
  · exact n8686_0_0j1
  · exact n8686_0_0j2
  · exact n8686_0_0j3
  · exact n8686_0_0j4
  · exact n8686_0_0j5
  · exact n8686_0_0j6
  · exact n8686_0_0j7
  · exact n8686_0_0j8
  · exact n8686_0_0j9
  · exact n8686_0_0j10
private theorem n8687_0_0j0 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t0
private theorem n8687_0_0j1 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t1
private theorem n8687_0_0j2 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t2
private theorem n8687_0_0j3 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t3
private theorem n8687_0_0j5 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t5
private theorem n8687_0_0j6 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8687_0_0v (fun _ => activeSpan134) n8687_0_0t6
private theorem n8687_0_0j7 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t7
private theorem n8687_0_0j8 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t8
private theorem n8687_0_0j9 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8687_0_0v (by simp) n8687_0_0t9
private theorem n8687_0_0j4 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8687_valid endpointValue8688_valid endpointPass8687_4
private theorem n8687_0_0j10 : SpanFeatureComponent (atomOwner ⟨8687,by decide⟩) 134 (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8687_valid endpointValue8688_valid endpointPass8687_10
theorem atomReplay8687 : Numerics.SpanFeatureBounds (atomOwner ⟨8687,by decide⟩) (atomSpan ⟨8687,by decide⟩) (atomLeft ⟨8687,by decide⟩) (atomRight ⟨8687,by decide⟩) := by
  have hs : atomSpan ⟨8687,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8687,by decide⟩ = (⟨759521099,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8687,by decide⟩ = (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8687_0_0j0
  · exact n8687_0_0j1
  · exact n8687_0_0j2
  · exact n8687_0_0j3
  · exact n8687_0_0j4
  · exact n8687_0_0j5
  · exact n8687_0_0j6
  · exact n8687_0_0j7
  · exact n8687_0_0j8
  · exact n8687_0_0j9
  · exact n8687_0_0j10
private theorem n8688_0_0j0 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t0
private theorem n8688_0_0j1 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t1
private theorem n8688_0_0j2 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t2
private theorem n8688_0_0j3 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t3
private theorem n8688_0_0j5 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t5
private theorem n8688_0_0j6 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8688_0_0v (fun _ => activeSpan134) n8688_0_0t6
private theorem n8688_0_0j7 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t7
private theorem n8688_0_0j8 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t8
private theorem n8688_0_0j9 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8688_0_0v (by simp) n8688_0_0t9
private theorem n8688_0_0j4 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8688_valid endpointValue8689_valid endpointPass8688_4
private theorem n8688_0_0j10 : SpanFeatureComponent (atomOwner ⟨8688,by decide⟩) 134 (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) (⟨17581873,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8688_valid endpointValue8689_valid endpointPass8688_10
theorem atomReplay8688 : Numerics.SpanFeatureBounds (atomOwner ⟨8688,by decide⟩) (atomSpan ⟨8688,by decide⟩) (atomLeft ⟨8688,by decide⟩) (atomRight ⟨8688,by decide⟩) := by
  have hs : atomSpan ⟨8688,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8688,by decide⟩ = (⟨30381159637,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8688,by decide⟩ = (⟨17581873,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8688_0_0j0
  · exact n8688_0_0j1
  · exact n8688_0_0j2
  · exact n8688_0_0j3
  · exact n8688_0_0j4
  · exact n8688_0_0j5
  · exact n8688_0_0j6
  · exact n8688_0_0j7
  · exact n8688_0_0j8
  · exact n8688_0_0j9
  · exact n8688_0_0j10
private theorem n8689_0_0j0 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t0
private theorem n8689_0_0j1 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t1
private theorem n8689_0_0j2 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t2
private theorem n8689_0_0j3 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t3
private theorem n8689_0_0j5 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t5
private theorem n8689_0_0j6 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8689_0_0v (fun _ => activeSpan134) n8689_0_0t6
private theorem n8689_0_0j7 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t7
private theorem n8689_0_0j8 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t8
private theorem n8689_0_0j9 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8689_0_0v (by simp) n8689_0_0t9
private theorem n8689_0_0j4 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8689_valid endpointValue8690_valid endpointPass8689_4
private theorem n8689_0_0j10 : SpanFeatureComponent (atomOwner ⟨8689,by decide⟩) 134 (⟨17581873,26214400,by decide,by decide⟩ : ℚ) (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8689_valid endpointValue8690_valid endpointPass8689_10
theorem atomReplay8689 : Numerics.SpanFeatureBounds (atomOwner ⟨8689,by decide⟩) (atomSpan ⟨8689,by decide⟩) (atomLeft ⟨8689,by decide⟩) (atomRight ⟨8689,by decide⟩) := by
  have hs : atomSpan ⟨8689,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8689,by decide⟩ = (⟨17581873,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8689,by decide⟩ = (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8689_0_0j0
  · exact n8689_0_0j1
  · exact n8689_0_0j2
  · exact n8689_0_0j3
  · exact n8689_0_0j4
  · exact n8689_0_0j5
  · exact n8689_0_0j6
  · exact n8689_0_0j7
  · exact n8689_0_0j8
  · exact n8689_0_0j9
  · exact n8689_0_0j10
private theorem n8690_0_0j0 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t0
private theorem n8690_0_0j1 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t1
private theorem n8690_0_0j2 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t2
private theorem n8690_0_0j3 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t3
private theorem n8690_0_0j5 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t5
private theorem n8690_0_0j6 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8690_0_0v (fun _ => activeSpan134) n8690_0_0t6
private theorem n8690_0_0j7 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t7
private theorem n8690_0_0j8 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t8
private theorem n8690_0_0j9 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8690_0_0v (by simp) n8690_0_0t9
private theorem n8690_0_0j4 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8690_valid endpointValue8691_valid endpointPass8690_4
private theorem n8690_0_0j10 : SpanFeatureComponent (atomOwner ⟨8690,by decide⟩) 134 (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8690_valid endpointValue8691_valid endpointPass8690_10
theorem atomReplay8690 : Numerics.SpanFeatureBounds (atomOwner ⟨8690,by decide⟩) (atomSpan ⟨8690,by decide⟩) (atomLeft ⟨8690,by decide⟩) (atomRight ⟨8690,by decide⟩) := by
  have hs : atomSpan ⟨8690,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8690,by decide⟩ = (⟨1215271787,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8690,by decide⟩ = (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8690_0_0j0
  · exact n8690_0_0j1
  · exact n8690_0_0j2
  · exact n8690_0_0j3
  · exact n8690_0_0j4
  · exact n8690_0_0j5
  · exact n8690_0_0j6
  · exact n8690_0_0j7
  · exact n8690_0_0j8
  · exact n8690_0_0j9
  · exact n8690_0_0j10
private theorem n8691_0_0j0 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t0
private theorem n8691_0_0j1 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t1
private theorem n8691_0_0j2 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t2
private theorem n8691_0_0j3 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t3
private theorem n8691_0_0j5 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t5
private theorem n8691_0_0j6 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8691_0_0v (fun _ => activeSpan134) n8691_0_0t6
private theorem n8691_0_0j7 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t7
private theorem n8691_0_0j8 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t8
private theorem n8691_0_0j9 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8691_0_0v (by simp) n8691_0_0t9
private theorem n8691_0_0j4 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8691_valid endpointValue8692_valid endpointPass8691_4
private theorem n8691_0_0j10 : SpanFeatureComponent (atomOwner ⟨8691,by decide⟩) 134 (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) (⟨225055071,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8691_valid endpointValue8692_valid endpointPass8691_10
theorem atomReplay8691 : Numerics.SpanFeatureBounds (atomOwner ⟨8691,by decide⟩) (atomSpan ⟨8691,by decide⟩) (atomLeft ⟨8691,by decide⟩) (atomRight ⟨8691,by decide⟩) := by
  have hs : atomSpan ⟨8691,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8691,by decide⟩ = (⟨3797764253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8691,by decide⟩ = (⟨225055071,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8691_0_0j0
  · exact n8691_0_0j1
  · exact n8691_0_0j2
  · exact n8691_0_0j3
  · exact n8691_0_0j4
  · exact n8691_0_0j5
  · exact n8691_0_0j6
  · exact n8691_0_0j7
  · exact n8691_0_0j8
  · exact n8691_0_0j9
  · exact n8691_0_0j10
private theorem n8692_0_0j0 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t0
private theorem n8692_0_0j1 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t1
private theorem n8692_0_0j2 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t2
private theorem n8692_0_0j3 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t3
private theorem n8692_0_0j5 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t5
private theorem n8692_0_0j6 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8692_0_0v (fun _ => activeSpan134) n8692_0_0t6
private theorem n8692_0_0j7 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t7
private theorem n8692_0_0j8 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t8
private theorem n8692_0_0j9 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8692_0_0v (by simp) n8692_0_0t9
private theorem n8692_0_0j4 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8692_valid endpointValue8693_valid endpointPass8692_4
private theorem n8692_0_0j10 : SpanFeatureComponent (atomOwner ⟨8692,by decide⟩) 134 (⟨225055071,335544320,by decide,by decide⟩ : ℚ) (⟨59341321,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8692_valid endpointValue8693_valid endpointPass8692_10
theorem atomReplay8692 : Numerics.SpanFeatureBounds (atomOwner ⟨8692,by decide⟩) (atomSpan ⟨8692,by decide⟩) (atomLeft ⟨8692,by decide⟩) (atomRight ⟨8692,by decide⟩) := by
  have hs : atomSpan ⟨8692,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8692,by decide⟩ = (⟨225055071,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8692,by decide⟩ = (⟨59341321,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8692_0_0j0
  · exact n8692_0_0j1
  · exact n8692_0_0j2
  · exact n8692_0_0j3
  · exact n8692_0_0j4
  · exact n8692_0_0j5
  · exact n8692_0_0j6
  · exact n8692_0_0j7
  · exact n8692_0_0j8
  · exact n8692_0_0j9
  · exact n8692_0_0j10
private theorem n8693_0_0j0 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t0
private theorem n8693_0_0j1 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t1
private theorem n8693_0_0j2 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t2
private theorem n8693_0_0j3 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t3
private theorem n8693_0_0j5 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t5
private theorem n8693_0_0j6 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8693_0_0v (fun _ => activeSpan134) n8693_0_0t6
private theorem n8693_0_0j7 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t7
private theorem n8693_0_0j8 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t8
private theorem n8693_0_0j9 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8693_0_0v (by simp) n8693_0_0t9
private theorem n8693_0_0j4 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8693_valid endpointValue8694_valid endpointPass8693_4
private theorem n8693_0_0j10 : SpanFeatureComponent (atomOwner ⟨8693,by decide⟩) 134 (⟨59341321,88473600,by decide,by decide⟩ : ℚ) (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8693_valid endpointValue8694_valid endpointPass8693_10
theorem atomReplay8693 : Numerics.SpanFeatureBounds (atomOwner ⟨8693,by decide⟩) (atomSpan ⟨8693,by decide⟩) (atomLeft ⟨8693,by decide⟩) (atomRight ⟨8693,by decide⟩) := by
  have hs : atomSpan ⟨8693,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8693,by decide⟩ = (⟨59341321,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8693,by decide⟩ = (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8693_0_0j0
  · exact n8693_0_0j1
  · exact n8693_0_0j2
  · exact n8693_0_0j3
  · exact n8693_0_0j4
  · exact n8693_0_0j5
  · exact n8693_0_0j6
  · exact n8693_0_0j7
  · exact n8693_0_0j8
  · exact n8693_0_0j9
  · exact n8693_0_0j10
private theorem n8694_0_0j0 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t0
private theorem n8694_0_0j1 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t1
private theorem n8694_0_0j2 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t2
private theorem n8694_0_0j3 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t3
private theorem n8694_0_0j5 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t5
private theorem n8694_0_0j6 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8694_0_0v (fun _ => activeSpan134) n8694_0_0t6
private theorem n8694_0_0j7 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t7
private theorem n8694_0_0j8 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t8
private theorem n8694_0_0j9 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8694_0_0v (by simp) n8694_0_0t9
private theorem n8694_0_0j4 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8694_valid endpointValue8695_valid endpointPass8694_4
private theorem n8694_0_0j10 : SpanFeatureComponent (atomOwner ⟨8694,by decide⟩) 134 (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) (⟨28132781,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8694_valid endpointValue8695_valid endpointPass8694_10
theorem atomReplay8694 : Numerics.SpanFeatureBounds (atomOwner ⟨8694,by decide⟩) (atomSpan ⟨8694,by decide⟩) (atomLeft ⟨8694,by decide⟩) (atomRight ⟨8694,by decide⟩) := by
  have hs : atomSpan ⟨8694,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8694,by decide⟩ = (⟨30383079319,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8694,by decide⟩ = (⟨28132781,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8694_0_0j0
  · exact n8694_0_0j1
  · exact n8694_0_0j2
  · exact n8694_0_0j3
  · exact n8694_0_0j4
  · exact n8694_0_0j5
  · exact n8694_0_0j6
  · exact n8694_0_0j7
  · exact n8694_0_0j8
  · exact n8694_0_0j9
  · exact n8694_0_0j10
private theorem n8695_0_0j0 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t0
private theorem n8695_0_0j1 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t1
private theorem n8695_0_0j2 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t2
private theorem n8695_0_0j3 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t3
private theorem n8695_0_0j5 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t5
private theorem n8695_0_0j6 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8695_0_0v (fun _ => activeSpan134) n8695_0_0t6
private theorem n8695_0_0j7 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t7
private theorem n8695_0_0j8 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t8
private theorem n8695_0_0j9 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8695_0_0v (by simp) n8695_0_0t9
private theorem n8695_0_0j4 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8695_valid endpointValue8696_valid endpointPass8695_4
private theorem n8695_0_0j10 : SpanFeatureComponent (atomOwner ⟨8695,by decide⟩) 134 (⟨28132781,41943040,by decide,by decide⟩ : ℚ) (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8695_valid endpointValue8696_valid endpointPass8695_10
theorem atomReplay8695 : Numerics.SpanFeatureBounds (atomOwner ⟨8695,by decide⟩) (atomSpan ⟨8695,by decide⟩) (atomLeft ⟨8695,by decide⟩) (atomRight ⟨8695,by decide⟩) := by
  have hs : atomSpan ⟨8695,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8695,by decide⟩ = (⟨28132781,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8695,by decide⟩ = (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8695_0_0j0
  · exact n8695_0_0j1
  · exact n8695_0_0j2
  · exact n8695_0_0j3
  · exact n8695_0_0j4
  · exact n8695_0_0j5
  · exact n8695_0_0j6
  · exact n8695_0_0j7
  · exact n8695_0_0j8
  · exact n8695_0_0j9
  · exact n8695_0_0j10
private theorem n8696_0_0j0 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t0
private theorem n8696_0_0j1 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t1
private theorem n8696_0_0j2 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t2
private theorem n8696_0_0j3 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t3
private theorem n8696_0_0j5 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t5
private theorem n8696_0_0j6 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8696_0_0v (fun _ => activeSpan134) n8696_0_0t6
private theorem n8696_0_0j7 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t7
private theorem n8696_0_0j8 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t8
private theorem n8696_0_0j9 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8696_0_0v (by simp) n8696_0_0t9
private theorem n8696_0_0j4 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8696_valid endpointValue8697_valid endpointPass8696_4
private theorem n8696_0_0j10 : SpanFeatureComponent (atomOwner ⟨8696,by decide⟩) 134 (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) (⟨94950173,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8696_valid endpointValue8697_valid endpointPass8696_10
theorem atomReplay8696 : Numerics.SpanFeatureBounds (atomOwner ⟨8696,by decide⟩) (atomSpan ⟨8696,by decide⟩) (atomLeft ⟨8696,by decide⟩) (atomRight ⟨8696,by decide⟩) := by
  have hs : atomSpan ⟨8696,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8696,by decide⟩ = (⟨30383728829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8696,by decide⟩ = (⟨94950173,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8696_0_0j0
  · exact n8696_0_0j1
  · exact n8696_0_0j2
  · exact n8696_0_0j3
  · exact n8696_0_0j4
  · exact n8696_0_0j5
  · exact n8696_0_0j6
  · exact n8696_0_0j7
  · exact n8696_0_0j8
  · exact n8696_0_0j9
  · exact n8696_0_0j10
private theorem n8697_0_0j0 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t0
private theorem n8697_0_0j1 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t1
private theorem n8697_0_0j2 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t2
private theorem n8697_0_0j3 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t3
private theorem n8697_0_0j5 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t5
private theorem n8697_0_0j6 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8697_0_0v (fun _ => activeSpan134) n8697_0_0t6
private theorem n8697_0_0j7 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t7
private theorem n8697_0_0j8 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t8
private theorem n8697_0_0j9 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8697_0_0v (by simp) n8697_0_0t9
private theorem n8697_0_0j4 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8697_valid endpointValue8698_valid endpointPass8697_4
private theorem n8697_0_0j10 : SpanFeatureComponent (atomOwner ⟨8697,by decide⟩) 134 (⟨94950173,141557760,by decide,by decide⟩ : ℚ) (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8697_valid endpointValue8698_valid endpointPass8697_10
theorem atomReplay8697 : Numerics.SpanFeatureBounds (atomOwner ⟨8697,by decide⟩) (atomSpan ⟨8697,by decide⟩) (atomLeft ⟨8697,by decide⟩) (atomRight ⟨8697,by decide⟩) := by
  have hs : atomSpan ⟨8697,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8697,by decide⟩ = (⟨94950173,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8697,by decide⟩ = (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8697_0_0j0
  · exact n8697_0_0j1
  · exact n8697_0_0j2
  · exact n8697_0_0j3
  · exact n8697_0_0j4
  · exact n8697_0_0j5
  · exact n8697_0_0j6
  · exact n8697_0_0j7
  · exact n8697_0_0j8
  · exact n8697_0_0j9
  · exact n8697_0_0j10
private theorem n8698_0_0j0 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t0
private theorem n8698_0_0j1 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t1
private theorem n8698_0_0j2 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t2
private theorem n8698_0_0j3 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t3
private theorem n8698_0_0j5 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t5
private theorem n8698_0_0j6 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8698_0_0v (fun _ => activeSpan134) n8698_0_0t6
private theorem n8698_0_0j7 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t7
private theorem n8698_0_0j8 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t8
private theorem n8698_0_0j9 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8698_0_0v (by simp) n8698_0_0t9
private theorem n8698_0_0j4 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8698_valid endpointValue8699_valid endpointPass8698_4
private theorem n8698_0_0j10 : SpanFeatureComponent (atomOwner ⟨8698,by decide⟩) 134 (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8698_valid endpointValue8699_valid endpointPass8698_10
theorem atomReplay8698 : Numerics.SpanFeatureBounds (atomOwner ⟨8698,by decide⟩) (atomSpan ⟨8698,by decide⟩) (atomLeft ⟨8698,by decide⟩) (atomRight ⟨8698,by decide⟩) := by
  have hs : atomSpan ⟨8698,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8698,by decide⟩ = (⟨1125347521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8698,by decide⟩ = (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8698_0_0j0
  · exact n8698_0_0j1
  · exact n8698_0_0j2
  · exact n8698_0_0j3
  · exact n8698_0_0j4
  · exact n8698_0_0j5
  · exact n8698_0_0j6
  · exact n8698_0_0j7
  · exact n8698_0_0j8
  · exact n8698_0_0j9
  · exact n8698_0_0j10
private theorem n8699_0_0j0 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t0
private theorem n8699_0_0j1 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t1
private theorem n8699_0_0j2 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t2
private theorem n8699_0_0j3 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t3
private theorem n8699_0_0j5 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t5
private theorem n8699_0_0j6 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8699_0_0v (fun _ => activeSpan134) n8699_0_0t6
private theorem n8699_0_0j7 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t7
private theorem n8699_0_0j8 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t8
private theorem n8699_0_0j9 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8699_0_0v (by simp) n8699_0_0t9
private theorem n8699_0_0j4 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8699_valid endpointValue8700_valid endpointPass8699_4
private theorem n8699_0_0j10 : SpanFeatureComponent (atomOwner ⟨8699,by decide⟩) 134 (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8699_valid endpointValue8700_valid endpointPass8699_10
theorem atomReplay8699 : Numerics.SpanFeatureBounds (atomOwner ⟨8699,by decide⟩) (atomSpan ⟨8699,by decide⟩) (atomLeft ⟨8699,by decide⟩) (atomRight ⟨8699,by decide⟩) := by
  have hs : atomSpan ⟨8699,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8699,by decide⟩ = (⟨3798088993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8699,by decide⟩ = (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8699_0_0j0
  · exact n8699_0_0j1
  · exact n8699_0_0j2
  · exact n8699_0_0j3
  · exact n8699_0_0j4
  · exact n8699_0_0j5
  · exact n8699_0_0j6
  · exact n8699_0_0j7
  · exact n8699_0_0j8
  · exact n8699_0_0j9
  · exact n8699_0_0j10
private theorem n8700_0_0j0 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t0
private theorem n8700_0_0j1 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t1
private theorem n8700_0_0j2 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t2
private theorem n8700_0_0j3 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t3
private theorem n8700_0_0j5 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t5
private theorem n8700_0_0j6 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8700_0_0v (fun _ => activeSpan134) n8700_0_0t6
private theorem n8700_0_0j7 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t7
private theorem n8700_0_0j8 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t8
private theorem n8700_0_0j9 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8700_0_0v (by simp) n8700_0_0t9
private theorem n8700_0_0j4 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8700_valid endpointValue8701_valid endpointPass8700_4
private theorem n8700_0_0j10 : SpanFeatureComponent (atomOwner ⟨8700,by decide⟩) 134 (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) (⟨4293,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8700_valid endpointValue8701_valid endpointPass8700_10
theorem atomReplay8700 : Numerics.SpanFeatureBounds (atomOwner ⟨8700,by decide⟩) (atomSpan ⟨8700,by decide⟩) (atomLeft ⟨8700,by decide⟩) (atomRight ⟨8700,by decide⟩) := by
  have hs : atomSpan ⟨8700,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8700,by decide⟩ = (⟨6077008397,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8700,by decide⟩ = (⟨4293,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8700_0_0j0
  · exact n8700_0_0j1
  · exact n8700_0_0j2
  · exact n8700_0_0j3
  · exact n8700_0_0j4
  · exact n8700_0_0j5
  · exact n8700_0_0j6
  · exact n8700_0_0j7
  · exact n8700_0_0j8
  · exact n8700_0_0j9
  · exact n8700_0_0j10
private theorem n8701_0_0j0 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t0
private theorem n8701_0_0j1 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t1
private theorem n8701_0_0j2 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t2
private theorem n8701_0_0j3 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t3
private theorem n8701_0_0j5 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t5
private theorem n8701_0_0j6 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8701_0_0v (fun _ => activeSpan134) n8701_0_0t6
private theorem n8701_0_0j7 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t7
private theorem n8701_0_0j8 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t8
private theorem n8701_0_0j9 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8701_0_0v (by simp) n8701_0_0t9
private theorem n8701_0_0j4 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8701_valid endpointValue8702_valid endpointPass8701_4
private theorem n8701_0_0j10 : SpanFeatureComponent (atomOwner ⟨8701,by decide⟩) 134 (⟨4293,6400,by decide,by decide⟩ : ℚ) (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8701_valid endpointValue8702_valid endpointPass8701_10
theorem atomReplay8701 : Numerics.SpanFeatureBounds (atomOwner ⟨8701,by decide⟩) (atomSpan ⟨8701,by decide⟩) (atomLeft ⟨8701,by decide⟩) (atomRight ⟨8701,by decide⟩) := by
  have hs : atomSpan ⟨8701,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8701,by decide⟩ = (⟨4293,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8701,by decide⟩ = (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8701_0_0j0
  · exact n8701_0_0j1
  · exact n8701_0_0j2
  · exact n8701_0_0j3
  · exact n8701_0_0j4
  · exact n8701_0_0j5
  · exact n8701_0_0j6
  · exact n8701_0_0j7
  · exact n8701_0_0j8
  · exact n8701_0_0j9
  · exact n8701_0_0j10
private theorem n8702_0_0j0 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t0
private theorem n8702_0_0j1 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t1
private theorem n8702_0_0j2 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t2
private theorem n8702_0_0j3 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t3
private theorem n8702_0_0j5 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t5
private theorem n8702_0_0j6 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8702_0_0v (fun _ => activeSpan134) n8702_0_0t6
private theorem n8702_0_0j7 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t7
private theorem n8702_0_0j8 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t8
private theorem n8702_0_0j9 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8702_0_0v (by simp) n8702_0_0t9
private theorem n8702_0_0j4 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8702_valid endpointValue8703_valid endpointPass8702_4
private theorem n8702_0_0j10 : SpanFeatureComponent (atomOwner ⟨8702,by decide⟩) 134 (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8702_valid endpointValue8703_valid endpointPass8702_10
theorem atomReplay8702 : Numerics.SpanFeatureBounds (atomOwner ⟨8702,by decide⟩) (atomSpan ⟨8702,by decide⟩) (atomLeft ⟨8702,by decide⟩) (atomRight ⟨8702,by decide⟩) := by
  have hs : atomSpan ⟨8702,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8702,by decide⟩ = (⟨6077141107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8702,by decide⟩ = (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8702_0_0j0
  · exact n8702_0_0j1
  · exact n8702_0_0j2
  · exact n8702_0_0j3
  · exact n8702_0_0j4
  · exact n8702_0_0j5
  · exact n8702_0_0j6
  · exact n8702_0_0j7
  · exact n8702_0_0j8
  · exact n8702_0_0j9
  · exact n8702_0_0j10
private theorem n8703_0_0j0 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t0
private theorem n8703_0_0j1 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t1
private theorem n8703_0_0j2 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t2
private theorem n8703_0_0j3 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t3
private theorem n8703_0_0j5 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t5
private theorem n8703_0_0j6 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8703_0_0v (fun _ => activeSpan134) n8703_0_0t6
private theorem n8703_0_0j7 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t7
private theorem n8703_0_0j8 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t8
private theorem n8703_0_0j9 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8703_0_0v (by simp) n8703_0_0t9
private theorem n8703_0_0j4 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8703_valid endpointValue8704_valid endpointPass8703_4
private theorem n8703_0_0j10 : SpanFeatureComponent (atomOwner ⟨8703,by decide⟩) 134 (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8703_valid endpointValue8704_valid endpointPass8703_10
theorem atomReplay8703 : Numerics.SpanFeatureBounds (atomOwner ⟨8703,by decide⟩) (atomSpan ⟨8703,by decide⟩) (atomLeft ⟨8703,by decide⟩) (atomRight ⟨8703,by decide⟩) := by
  have hs : atomSpan ⟨8703,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8703,by decide⟩ = (⟨3798254879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8703,by decide⟩ = (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8703_0_0j0
  · exact n8703_0_0j1
  · exact n8703_0_0j2
  · exact n8703_0_0j3
  · exact n8703_0_0j4
  · exact n8703_0_0j5
  · exact n8703_0_0j6
  · exact n8703_0_0j7
  · exact n8703_0_0j8
  · exact n8703_0_0j9
  · exact n8703_0_0j10

theorem replayPart271 : CoversIndices AtomReplayed 8672 8704 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8672 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8672
  · intro h
    exact atomReplay8673
  · intro h
    exact atomReplay8674
  · intro h
    exact atomReplay8675
  · intro h
    exact atomReplay8676
  · intro h
    exact atomReplay8677
  · intro h
    exact atomReplay8678
  · intro h
    exact atomReplay8679
  · intro h
    exact atomReplay8680
  · intro h
    exact atomReplay8681
  · intro h
    exact atomReplay8682
  · intro h
    exact atomReplay8683
  · intro h
    exact atomReplay8684
  · intro h
    exact atomReplay8685
  · intro h
    exact atomReplay8686
  · intro h
    exact atomReplay8687
  · intro h
    exact atomReplay8688
  · intro h
    exact atomReplay8689
  · intro h
    exact atomReplay8690
  · intro h
    exact atomReplay8691
  · intro h
    exact atomReplay8692
  · intro h
    exact atomReplay8693
  · intro h
    exact atomReplay8694
  · intro h
    exact atomReplay8695
  · intro h
    exact atomReplay8696
  · intro h
    exact atomReplay8697
  · intro h
    exact atomReplay8698
  · intro h
    exact atomReplay8699
  · intro h
    exact atomReplay8700
  · intro h
    exact atomReplay8701
  · intro h
    exact atomReplay8702
  · intro h
    exact atomReplay8703
end Frankl.CertificateFeature
