import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part178
import Frankl.CertificateFeatureReplay.Part176
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5696_0_0j0 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t0
private theorem n5696_0_0j1 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t1
private theorem n5696_0_0j2 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t2
private theorem n5696_0_0j3 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t3
private theorem n5696_0_0j5 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t5
private theorem n5696_0_0j6 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5696_0_0v (fun _ => activeSpan129) n5696_0_0t6
private theorem n5696_0_0j7 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t7
private theorem n5696_0_0j8 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t8
private theorem n5696_0_0j9 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5696_0_0v (by simp) n5696_0_0t9
private theorem n5696_0_0j4 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5696_valid endpointValue5697_valid endpointPass5696_4
private theorem n5696_0_0j10 : SpanFeatureComponent (atomOwner ⟨5696,by decide⟩) 129 (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5696_valid endpointValue5697_valid endpointPass5696_10
theorem atomReplay5696 : Numerics.SpanFeatureBounds (atomOwner ⟨5696,by decide⟩) (atomSpan ⟨5696,by decide⟩) (atomLeft ⟨5696,by decide⟩) (atomRight ⟨5696,by decide⟩) := by
  have hs : atomSpan ⟨5696,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5696,by decide⟩ = (⟨29279811239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5696,by decide⟩ = (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5696_0_0j0
  · exact n5696_0_0j1
  · exact n5696_0_0j2
  · exact n5696_0_0j3
  · exact n5696_0_0j4
  · exact n5696_0_0j5
  · exact n5696_0_0j6
  · exact n5696_0_0j7
  · exact n5696_0_0j8
  · exact n5696_0_0j9
  · exact n5696_0_0j10
private theorem n5697_0_0j0 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t0
private theorem n5697_0_0j1 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t1
private theorem n5697_0_0j2 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t2
private theorem n5697_0_0j3 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t3
private theorem n5697_0_0j5 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t5
private theorem n5697_0_0j6 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5697_0_0v (fun _ => activeSpan129) n5697_0_0t6
private theorem n5697_0_0j7 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t7
private theorem n5697_0_0j8 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t8
private theorem n5697_0_0j9 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5697_0_0v (by simp) n5697_0_0t9
private theorem n5697_0_0j4 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5697_valid endpointValue5698_valid endpointPass5697_4
private theorem n5697_0_0j10 : SpanFeatureComponent (atomOwner ⟨5697,by decide⟩) 129 (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5697_valid endpointValue5698_valid endpointPass5697_10
theorem atomReplay5697 : Numerics.SpanFeatureBounds (atomOwner ⟨5697,by decide⟩) (atomSpan ⟨5697,by decide⟩) (atomLeft ⟨5697,by decide⟩) (atomRight ⟨5697,by decide⟩) := by
  have hs : atomSpan ⟨5697,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5697,by decide⟩ = (⟨732005287,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5697,by decide⟩ = (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5697_0_0j0
  · exact n5697_0_0j1
  · exact n5697_0_0j2
  · exact n5697_0_0j3
  · exact n5697_0_0j4
  · exact n5697_0_0j5
  · exact n5697_0_0j6
  · exact n5697_0_0j7
  · exact n5697_0_0j8
  · exact n5697_0_0j9
  · exact n5697_0_0j10
private theorem n5698_0_0j0 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t0
private theorem n5698_0_0j1 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t1
private theorem n5698_0_0j2 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t2
private theorem n5698_0_0j3 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t3
private theorem n5698_0_0j5 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t5
private theorem n5698_0_0j6 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5698_0_0v (fun _ => activeSpan129) n5698_0_0t6
private theorem n5698_0_0j7 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t7
private theorem n5698_0_0j8 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t8
private theorem n5698_0_0j9 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5698_0_0v (by simp) n5698_0_0t9
private theorem n5698_0_0j4 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5698_valid endpointValue5699_valid endpointPass5698_4
private theorem n5698_0_0j10 : SpanFeatureComponent (atomOwner ⟨5698,by decide⟩) 129 (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) (⟨91503169,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5698_valid endpointValue5699_valid endpointPass5698_10
theorem atomReplay5698 : Numerics.SpanFeatureBounds (atomOwner ⟨5698,by decide⟩) (atomSpan ⟨5698,by decide⟩) (atomLeft ⟨5698,by decide⟩) (atomRight ⟨5698,by decide⟩) := by
  have hs : atomSpan ⟨5698,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5698,by decide⟩ = (⟨1084467127,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5698,by decide⟩ = (⟨91503169,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5698_0_0j0
  · exact n5698_0_0j1
  · exact n5698_0_0j2
  · exact n5698_0_0j3
  · exact n5698_0_0j4
  · exact n5698_0_0j5
  · exact n5698_0_0j6
  · exact n5698_0_0j7
  · exact n5698_0_0j8
  · exact n5698_0_0j9
  · exact n5698_0_0j10
private theorem n5699_0_0j0 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t0
private theorem n5699_0_0j1 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t1
private theorem n5699_0_0j2 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t2
private theorem n5699_0_0j3 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t3
private theorem n5699_0_0j5 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t5
private theorem n5699_0_0j6 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5699_0_0v (fun _ => activeSpan129) n5699_0_0t6
private theorem n5699_0_0j7 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t7
private theorem n5699_0_0j8 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t8
private theorem n5699_0_0j9 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5699_0_0v (by simp) n5699_0_0t9
private theorem n5699_0_0j4 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5699_valid endpointValue5700_valid endpointPass5699_4
private theorem n5699_0_0j10 : SpanFeatureComponent (atomOwner ⟨5699,by decide⟩) 129 (⟨91503169,141557760,by decide,by decide⟩ : ℚ) (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5699_valid endpointValue5700_valid endpointPass5699_10
theorem atomReplay5699 : Numerics.SpanFeatureBounds (atomOwner ⟨5699,by decide⟩) (atomSpan ⟨5699,by decide⟩) (atomLeft ⟨5699,by decide⟩) (atomRight ⟨5699,by decide⟩) := by
  have hs : atomSpan ⟨5699,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5699,by decide⟩ = (⟨91503169,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5699,by decide⟩ = (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5699_0_0j0
  · exact n5699_0_0j1
  · exact n5699_0_0j2
  · exact n5699_0_0j3
  · exact n5699_0_0j4
  · exact n5699_0_0j5
  · exact n5699_0_0j6
  · exact n5699_0_0j7
  · exact n5699_0_0j8
  · exact n5699_0_0j9
  · exact n5699_0_0j10
private theorem n5700_0_0j0 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t0
private theorem n5700_0_0j1 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t1
private theorem n5700_0_0j2 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t2
private theorem n5700_0_0j3 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t3
private theorem n5700_0_0j5 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t5
private theorem n5700_0_0j6 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5700_0_0v (fun _ => activeSpan129) n5700_0_0t6
private theorem n5700_0_0j7 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t7
private theorem n5700_0_0j8 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t8
private theorem n5700_0_0j9 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5700_0_0v (by simp) n5700_0_0t9
private theorem n5700_0_0j4 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5700_valid endpointValue5701_valid endpointPass5700_4
private theorem n5700_0_0j10 : SpanFeatureComponent (atomOwner ⟨5700,by decide⟩) 129 (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) (⟨135563979,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5700_valid endpointValue5701_valid endpointPass5700_10
theorem atomReplay5700 : Numerics.SpanFeatureBounds (atomOwner ⟨5700,by decide⟩) (atomSpan ⟨5700,by decide⟩) (atomLeft ⟨5700,by decide⟩) (atomRight ⟨5700,by decide⟩) := by
  have hs : atomSpan ⟨5700,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5700,by decide⟩ = (⟨29281416427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5700,by decide⟩ = (⟨135563979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5700_0_0j0
  · exact n5700_0_0j1
  · exact n5700_0_0j2
  · exact n5700_0_0j3
  · exact n5700_0_0j4
  · exact n5700_0_0j5
  · exact n5700_0_0j6
  · exact n5700_0_0j7
  · exact n5700_0_0j8
  · exact n5700_0_0j9
  · exact n5700_0_0j10
private theorem n5701_0_0j0 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t0
private theorem n5701_0_0j1 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t1
private theorem n5701_0_0j2 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t2
private theorem n5701_0_0j3 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t3
private theorem n5701_0_0j5 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t5
private theorem n5701_0_0j6 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5701_0_0v (fun _ => activeSpan129) n5701_0_0t6
private theorem n5701_0_0j7 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t7
private theorem n5701_0_0j8 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t8
private theorem n5701_0_0j9 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5701_0_0v (by simp) n5701_0_0t9
private theorem n5701_0_0j4 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5701_valid endpointValue5702_valid endpointPass5701_4
private theorem n5701_0_0j10 : SpanFeatureComponent (atomOwner ⟨5701,by decide⟩) 129 (⟨135563979,209715200,by decide,by decide⟩ : ℚ) (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5701_valid endpointValue5702_valid endpointPass5701_10
theorem atomReplay5701 : Numerics.SpanFeatureBounds (atomOwner ⟨5701,by decide⟩) (atomSpan ⟨5701,by decide⟩) (atomLeft ⟨5701,by decide⟩) (atomRight ⟨5701,by decide⟩) := by
  have hs : atomSpan ⟨5701,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5701,by decide⟩ = (⟨135563979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5701,by decide⟩ = (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5701_0_0j0
  · exact n5701_0_0j1
  · exact n5701_0_0j2
  · exact n5701_0_0j3
  · exact n5701_0_0j4
  · exact n5701_0_0j5
  · exact n5701_0_0j6
  · exact n5701_0_0j7
  · exact n5701_0_0j8
  · exact n5701_0_0j9
  · exact n5701_0_0j10
private theorem n5702_0_0j0 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t0
private theorem n5702_0_0j1 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t1
private theorem n5702_0_0j2 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t2
private theorem n5702_0_0j3 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t3
private theorem n5702_0_0j5 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t5
private theorem n5702_0_0j6 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5702_0_0v (fun _ => activeSpan129) n5702_0_0t6
private theorem n5702_0_0j7 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t7
private theorem n5702_0_0j8 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t8
private theorem n5702_0_0j9 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5702_0_0v (by simp) n5702_0_0t9
private theorem n5702_0_0j4 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5702_valid endpointValue5703_valid endpointPass5702_4
private theorem n5702_0_0j10 : SpanFeatureComponent (atomOwner ⟨5702,by decide⟩) 129 (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) (⟨7149079,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5702_valid endpointValue5703_valid endpointPass5702_10
theorem atomReplay5702 : Numerics.SpanFeatureBounds (atomOwner ⟨5702,by decide⟩) (atomSpan ⟨5702,by decide⟩) (atomLeft ⟨5702,by decide⟩) (atomRight ⟨5702,by decide⟩) := by
  have hs : atomSpan ⟨5702,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5702,by decide⟩ = (⟨5856444637,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5702,by decide⟩ = (⟨7149079,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5702_0_0j0
  · exact n5702_0_0j1
  · exact n5702_0_0j2
  · exact n5702_0_0j3
  · exact n5702_0_0j4
  · exact n5702_0_0j5
  · exact n5702_0_0j6
  · exact n5702_0_0j7
  · exact n5702_0_0j8
  · exact n5702_0_0j9
  · exact n5702_0_0j10
private theorem n5703_0_0j0 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t0
private theorem n5703_0_0j1 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t1
private theorem n5703_0_0j2 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t2
private theorem n5703_0_0j3 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t3
private theorem n5703_0_0j5 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t5
private theorem n5703_0_0j6 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5703_0_0v (fun _ => activeSpan129) n5703_0_0t6
private theorem n5703_0_0j7 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t7
private theorem n5703_0_0j8 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t8
private theorem n5703_0_0j9 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5703_0_0v (by simp) n5703_0_0t9
private theorem n5703_0_0j4 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5703_valid endpointValue5704_valid endpointPass5703_4
private theorem n5703_0_0j10 : SpanFeatureComponent (atomOwner ⟨5703,by decide⟩) 129 (⟨7149079,11059200,by decide,by decide⟩ : ℚ) (⟨216911353,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5703_valid endpointValue5704_valid endpointPass5703_10
theorem atomReplay5703 : Numerics.SpanFeatureBounds (atomOwner ⟨5703,by decide⟩) (atomSpan ⟨5703,by decide⟩) (atomLeft ⟨5703,by decide⟩) (atomRight ⟨5703,by decide⟩) := by
  have hs : atomSpan ⟨5703,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5703,by decide⟩ = (⟨7149079,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5703,by decide⟩ = (⟨216911353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5703_0_0j0
  · exact n5703_0_0j1
  · exact n5703_0_0j2
  · exact n5703_0_0j3
  · exact n5703_0_0j4
  · exact n5703_0_0j5
  · exact n5703_0_0j6
  · exact n5703_0_0j7
  · exact n5703_0_0j8
  · exact n5703_0_0j9
  · exact n5703_0_0j10
private theorem n5704_0_0j0 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t0
private theorem n5704_0_0j1 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t1
private theorem n5704_0_0j2 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t2
private theorem n5704_0_0j3 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t3
private theorem n5704_0_0j5 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t5
private theorem n5704_0_0j6 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5704_0_0v (fun _ => activeSpan129) n5704_0_0t6
private theorem n5704_0_0j7 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t7
private theorem n5704_0_0j8 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t8
private theorem n5704_0_0j9 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5704_0_0v (by simp) n5704_0_0t9
private theorem n5704_0_0j4 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5704_valid endpointValue5705_valid endpointPass5704_4
private theorem n5704_0_0j10 : SpanFeatureComponent (atomOwner ⟨5704,by decide⟩) 129 (⟨216911353,335544320,by decide,by decide⟩ : ℚ) (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5704_valid endpointValue5705_valid endpointPass5704_10
theorem atomReplay5704 : Numerics.SpanFeatureBounds (atomOwner ⟨5704,by decide⟩) (atomSpan ⟨5704,by decide⟩) (atomLeft ⟨5704,by decide⟩) (atomRight ⟨5704,by decide⟩) := by
  have hs : atomSpan ⟨5704,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5704,by decide⟩ = (⟨216911353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5704,by decide⟩ = (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5704_0_0j0
  · exact n5704_0_0j1
  · exact n5704_0_0j2
  · exact n5704_0_0j3
  · exact n5704_0_0j4
  · exact n5704_0_0j5
  · exact n5704_0_0j6
  · exact n5704_0_0j7
  · exact n5704_0_0j8
  · exact n5704_0_0j9
  · exact n5704_0_0j10
private theorem n5705_0_0j0 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t0
private theorem n5705_0_0j1 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t1
private theorem n5705_0_0j2 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t2
private theorem n5705_0_0j3 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t3
private theorem n5705_0_0j5 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t5
private theorem n5705_0_0j6 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5705_0_0v (fun _ => activeSpan129) n5705_0_0t6
private theorem n5705_0_0j7 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t7
private theorem n5705_0_0j8 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t8
private theorem n5705_0_0j9 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5705_0_0v (by simp) n5705_0_0t9
private theorem n5705_0_0j4 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5705_valid endpointValue5706_valid endpointPass5705_4
private theorem n5705_0_0j10 : SpanFeatureComponent (atomOwner ⟨5705,by decide⟩) 129 (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5705_valid endpointValue5706_valid endpointPass5705_10
theorem atomReplay5705 : Numerics.SpanFeatureBounds (atomOwner ⟨5705,by decide⟩) (atomSpan ⟨5705,by decide⟩) (atomLeft ⟨5705,by decide⟩) (atomRight ⟨5705,by decide⟩) := by
  have hs : atomSpan ⟨5705,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5705,by decide⟩ = (⟨3660429799,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5705,by decide⟩ = (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5705_0_0j0
  · exact n5705_0_0j1
  · exact n5705_0_0j2
  · exact n5705_0_0j3
  · exact n5705_0_0j4
  · exact n5705_0_0j5
  · exact n5705_0_0j6
  · exact n5705_0_0j7
  · exact n5705_0_0j8
  · exact n5705_0_0j9
  · exact n5705_0_0j10
private theorem n5706_0_0j0 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t0
private theorem n5706_0_0j1 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t1
private theorem n5706_0_0j2 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t2
private theorem n5706_0_0j3 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t3
private theorem n5706_0_0j5 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t5
private theorem n5706_0_0j6 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5706_0_0v (fun _ => activeSpan129) n5706_0_0t6
private theorem n5706_0_0j7 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t7
private theorem n5706_0_0j8 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t8
private theorem n5706_0_0j9 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5706_0_0v (by simp) n5706_0_0t9
private theorem n5706_0_0j4 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5706_valid endpointValue5707_valid endpointPass5706_4
private theorem n5706_0_0j10 : SpanFeatureComponent (atomOwner ⟨5706,by decide⟩) 129 (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) (⟨3389381,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5706_valid endpointValue5707_valid endpointPass5706_10
theorem atomReplay5706 : Numerics.SpanFeatureBounds (atomOwner ⟨5706,by decide⟩) (atomSpan ⟨5706,by decide⟩) (atomLeft ⟨5706,by decide⟩) (atomRight ⟨5706,by decide⟩) := by
  have hs : atomSpan ⟨5706,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5706,by decide⟩ = (⟨29283844789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5706,by decide⟩ = (⟨3389381,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5706_0_0j0
  · exact n5706_0_0j1
  · exact n5706_0_0j2
  · exact n5706_0_0j3
  · exact n5706_0_0j4
  · exact n5706_0_0j5
  · exact n5706_0_0j6
  · exact n5706_0_0j7
  · exact n5706_0_0j8
  · exact n5706_0_0j9
  · exact n5706_0_0j10
private theorem n5707_0_0j0 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t0
private theorem n5707_0_0j1 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t1
private theorem n5707_0_0j2 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t2
private theorem n5707_0_0j3 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t3
private theorem n5707_0_0j5 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t5
private theorem n5707_0_0j6 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5707_0_0v (fun _ => activeSpan129) n5707_0_0t6
private theorem n5707_0_0j7 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t7
private theorem n5707_0_0j8 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t8
private theorem n5707_0_0j9 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5707_0_0v (by simp) n5707_0_0t9
private theorem n5707_0_0j4 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5707_valid endpointValue5708_valid endpointPass5707_4
private theorem n5707_0_0j10 : SpanFeatureComponent (atomOwner ⟨5707,by decide⟩) 129 (⟨3389381,5242880,by decide,by decide⟩ : ℚ) (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5707_valid endpointValue5708_valid endpointPass5707_10
theorem atomReplay5707 : Numerics.SpanFeatureBounds (atomOwner ⟨5707,by decide⟩) (atomSpan ⟨5707,by decide⟩) (atomLeft ⟨5707,by decide⟩) (atomRight ⟨5707,by decide⟩) := by
  have hs : atomSpan ⟨5707,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5707,by decide⟩ = (⟨3389381,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5707,by decide⟩ = (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5707_0_0j0
  · exact n5707_0_0j1
  · exact n5707_0_0j2
  · exact n5707_0_0j3
  · exact n5707_0_0j4
  · exact n5707_0_0j5
  · exact n5707_0_0j6
  · exact n5707_0_0j7
  · exact n5707_0_0j8
  · exact n5707_0_0j9
  · exact n5707_0_0j10
private theorem n5708_0_0j0 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t0
private theorem n5708_0_0j1 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t1
private theorem n5708_0_0j2 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t2
private theorem n5708_0_0j3 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t3
private theorem n5708_0_0j5 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t5
private theorem n5708_0_0j6 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5708_0_0v (fun _ => activeSpan129) n5708_0_0t6
private theorem n5708_0_0j7 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t7
private theorem n5708_0_0j8 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t8
private theorem n5708_0_0j9 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5708_0_0v (by simp) n5708_0_0t9
private theorem n5708_0_0j4 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5708_valid endpointValue5709_valid endpointPass5708_4
private theorem n5708_0_0j10 : SpanFeatureComponent (atomOwner ⟨5708,by decide⟩) 129 (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5708_valid endpointValue5709_valid endpointPass5708_10
theorem atomReplay5708 : Numerics.SpanFeatureBounds (atomOwner ⟨5708,by decide⟩) (atomSpan ⟨5708,by decide⟩) (atomLeft ⟨5708,by decide⟩) (atomRight ⟨5708,by decide⟩) := by
  have hs : atomSpan ⟨5708,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5708,by decide⟩ = (⟨29284659539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5708,by decide⟩ = (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5708_0_0j0
  · exact n5708_0_0j1
  · exact n5708_0_0j2
  · exact n5708_0_0j3
  · exact n5708_0_0j4
  · exact n5708_0_0j5
  · exact n5708_0_0j6
  · exact n5708_0_0j7
  · exact n5708_0_0j8
  · exact n5708_0_0j9
  · exact n5708_0_0j10
private theorem n5709_0_0j0 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t0
private theorem n5709_0_0j1 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t1
private theorem n5709_0_0j2 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t2
private theorem n5709_0_0j3 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t3
private theorem n5709_0_0j5 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t5
private theorem n5709_0_0j6 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5709_0_0v (fun _ => activeSpan129) n5709_0_0t6
private theorem n5709_0_0j7 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t7
private theorem n5709_0_0j8 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t8
private theorem n5709_0_0j9 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5709_0_0v (by simp) n5709_0_0t9
private theorem n5709_0_0j4 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5709_valid endpointValue5710_valid endpointPass5709_4
private theorem n5709_0_0j10 : SpanFeatureComponent (atomOwner ⟨5709,by decide⟩) 129 (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5709_valid endpointValue5710_valid endpointPass5709_10
theorem atomReplay5709 : Numerics.SpanFeatureBounds (atomOwner ⟨5709,by decide⟩) (atomSpan ⟨5709,by decide⟩) (atomLeft ⟨5709,by decide⟩) (atomRight ⟨5709,by decide⟩) := by
  have hs : atomSpan ⟨5709,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5709,by decide⟩ = (⟨732126697,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5709,by decide⟩ = (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5709_0_0j0
  · exact n5709_0_0j1
  · exact n5709_0_0j2
  · exact n5709_0_0j3
  · exact n5709_0_0j4
  · exact n5709_0_0j5
  · exact n5709_0_0j6
  · exact n5709_0_0j7
  · exact n5709_0_0j8
  · exact n5709_0_0j9
  · exact n5709_0_0j10
private theorem n5710_0_0j0 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t0
private theorem n5710_0_0j1 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t1
private theorem n5710_0_0j2 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t2
private theorem n5710_0_0j3 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t3
private theorem n5710_0_0j5 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t5
private theorem n5710_0_0j6 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5710_0_0v (fun _ => activeSpan129) n5710_0_0t6
private theorem n5710_0_0j7 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t7
private theorem n5710_0_0j8 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t8
private theorem n5710_0_0j9 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5710_0_0v (by simp) n5710_0_0t9
private theorem n5710_0_0j4 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5710_valid endpointValue5711_valid endpointPass5710_4
private theorem n5710_0_0j10 : SpanFeatureComponent (atomOwner ⟨5710,by decide⟩) 129 (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) (⟨57198997,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5710_valid endpointValue5711_valid endpointPass5710_10
theorem atomReplay5710 : Numerics.SpanFeatureBounds (atomOwner ⟨5710,by decide⟩) (atomSpan ⟨5710,by decide⟩) (atomLeft ⟨5710,by decide⟩) (atomRight ⟨5710,by decide⟩) := by
  have hs : atomSpan ⟨5710,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5710,by decide⟩ = (⟨1084647291,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5710,by decide⟩ = (⟨57198997,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5710_0_0j0
  · exact n5710_0_0j1
  · exact n5710_0_0j2
  · exact n5710_0_0j3
  · exact n5710_0_0j4
  · exact n5710_0_0j5
  · exact n5710_0_0j6
  · exact n5710_0_0j7
  · exact n5710_0_0j8
  · exact n5710_0_0j9
  · exact n5710_0_0j10
private theorem n5711_0_0j0 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t0
private theorem n5711_0_0j1 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t1
private theorem n5711_0_0j2 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t2
private theorem n5711_0_0j3 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t3
private theorem n5711_0_0j5 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t5
private theorem n5711_0_0j6 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5711_0_0v (fun _ => activeSpan129) n5711_0_0t6
private theorem n5711_0_0j7 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t7
private theorem n5711_0_0j8 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t8
private theorem n5711_0_0j9 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5711_0_0v (by simp) n5711_0_0t9
private theorem n5711_0_0j4 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5711_valid endpointValue5712_valid endpointPass5711_4
private theorem n5711_0_0j10 : SpanFeatureComponent (atomOwner ⟨5711,by decide⟩) 129 (⟨57198997,88473600,by decide,by decide⟩ : ℚ) (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5711_valid endpointValue5712_valid endpointPass5711_10
theorem atomReplay5711 : Numerics.SpanFeatureBounds (atomOwner ⟨5711,by decide⟩) (atomSpan ⟨5711,by decide⟩) (atomLeft ⟨5711,by decide⟩) (atomRight ⟨5711,by decide⟩) := by
  have hs : atomSpan ⟨5711,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5711,by decide⟩ = (⟨57198997,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5711,by decide⟩ = (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5711_0_0j0
  · exact n5711_0_0j1
  · exact n5711_0_0j2
  · exact n5711_0_0j3
  · exact n5711_0_0j4
  · exact n5711_0_0j5
  · exact n5711_0_0j6
  · exact n5711_0_0j7
  · exact n5711_0_0j8
  · exact n5711_0_0j9
  · exact n5711_0_0j10
private theorem n5712_0_0j0 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t0
private theorem n5712_0_0j1 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t1
private theorem n5712_0_0j2 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t2
private theorem n5712_0_0j3 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t3
private theorem n5712_0_0j5 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t5
private theorem n5712_0_0j6 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5712_0_0v (fun _ => activeSpan129) n5712_0_0t6
private theorem n5712_0_0j7 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t7
private theorem n5712_0_0j8 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t8
private theorem n5712_0_0j9 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5712_0_0v (by simp) n5712_0_0t9
private theorem n5712_0_0j4 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5712_valid endpointValue5713_valid endpointPass5712_4
private theorem n5712_0_0j10 : SpanFeatureComponent (atomOwner ⟨5712,by decide⟩) 129 (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) (⟨135586609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5712_valid endpointValue5713_valid endpointPass5712_10
theorem atomReplay5712 : Numerics.SpanFeatureBounds (atomOwner ⟨5712,by decide⟩) (atomSpan ⟨5712,by decide⟩) (atomLeft ⟨5712,by decide⟩) (atomRight ⟨5712,by decide⟩) := by
  have hs : atomSpan ⟨5712,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5712,by decide⟩ = (⟨5857259339,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5712,by decide⟩ = (⟨135586609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5712_0_0j0
  · exact n5712_0_0j1
  · exact n5712_0_0j2
  · exact n5712_0_0j3
  · exact n5712_0_0j4
  · exact n5712_0_0j5
  · exact n5712_0_0j6
  · exact n5712_0_0j7
  · exact n5712_0_0j8
  · exact n5712_0_0j9
  · exact n5712_0_0j10
private theorem n5713_0_0j0 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t0
private theorem n5713_0_0j1 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t1
private theorem n5713_0_0j2 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t2
private theorem n5713_0_0j3 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t3
private theorem n5713_0_0j5 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t5
private theorem n5713_0_0j6 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5713_0_0v (fun _ => activeSpan129) n5713_0_0t6
private theorem n5713_0_0j7 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t7
private theorem n5713_0_0j8 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t8
private theorem n5713_0_0j9 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5713_0_0v (by simp) n5713_0_0t9
private theorem n5713_0_0j4 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5713_valid endpointValue5714_valid endpointPass5713_4
private theorem n5713_0_0j10 : SpanFeatureComponent (atomOwner ⟨5713,by decide⟩) 129 (⟨135586609,209715200,by decide,by decide⟩ : ℚ) (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5713_valid endpointValue5714_valid endpointPass5713_10
theorem atomReplay5713 : Numerics.SpanFeatureBounds (atomOwner ⟨5713,by decide⟩) (atomSpan ⟨5713,by decide⟩) (atomLeft ⟨5713,by decide⟩) (atomRight ⟨5713,by decide⟩) := by
  have hs : atomSpan ⟨5713,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5713,by decide⟩ = (⟨135586609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5713,by decide⟩ = (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5713_0_0j0
  · exact n5713_0_0j1
  · exact n5713_0_0j2
  · exact n5713_0_0j3
  · exact n5713_0_0j4
  · exact n5713_0_0j5
  · exact n5713_0_0j6
  · exact n5713_0_0j7
  · exact n5713_0_0j8
  · exact n5713_0_0j9
  · exact n5713_0_0j10
private theorem n5714_0_0j0 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t0
private theorem n5714_0_0j1 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t1
private theorem n5714_0_0j2 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t2
private theorem n5714_0_0j3 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t3
private theorem n5714_0_0j5 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t5
private theorem n5714_0_0j6 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5714_0_0v (fun _ => activeSpan129) n5714_0_0t6
private theorem n5714_0_0j7 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t7
private theorem n5714_0_0j8 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t8
private theorem n5714_0_0j9 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5714_0_0v (by simp) n5714_0_0t9
private theorem n5714_0_0j4 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5714_valid endpointValue5715_valid endpointPass5714_4
private theorem n5714_0_0j10 : SpanFeatureComponent (atomOwner ⟨5714,by decide⟩) 129 (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) (⟨457617673,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5714_valid endpointValue5715_valid endpointPass5714_10
theorem atomReplay5714 : Numerics.SpanFeatureBounds (atomOwner ⟨5714,by decide⟩) (atomSpan ⟨5714,by decide⟩) (atomLeft ⟨5714,by decide⟩) (atomRight ⟨5714,by decide⟩) := by
  have hs : atomSpan ⟨5714,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5714,by decide⟩ = (⟨5857423801,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5714,by decide⟩ = (⟨457617673,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5714_0_0j0
  · exact n5714_0_0j1
  · exact n5714_0_0j2
  · exact n5714_0_0j3
  · exact n5714_0_0j4
  · exact n5714_0_0j5
  · exact n5714_0_0j6
  · exact n5714_0_0j7
  · exact n5714_0_0j8
  · exact n5714_0_0j9
  · exact n5714_0_0j10
private theorem n5715_0_0j0 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t0
private theorem n5715_0_0j1 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t1
private theorem n5715_0_0j2 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t2
private theorem n5715_0_0j3 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t3
private theorem n5715_0_0j5 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t5
private theorem n5715_0_0j6 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5715_0_0v (fun _ => activeSpan129) n5715_0_0t6
private theorem n5715_0_0j7 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t7
private theorem n5715_0_0j8 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t8
private theorem n5715_0_0j9 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5715_0_0v (by simp) n5715_0_0t9
private theorem n5715_0_0j4 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5715_valid endpointValue5716_valid endpointPass5715_4
private theorem n5715_0_0j10 : SpanFeatureComponent (atomOwner ⟨5715,by decide⟩) 129 (⟨457617673,707788800,by decide,by decide⟩ : ℚ) (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5715_valid endpointValue5716_valid endpointPass5715_10
theorem atomReplay5715 : Numerics.SpanFeatureBounds (atomOwner ⟨5715,by decide⟩) (atomSpan ⟨5715,by decide⟩) (atomLeft ⟨5715,by decide⟩) (atomRight ⟨5715,by decide⟩) := by
  have hs : atomSpan ⟨5715,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5715,by decide⟩ = (⟨457617673,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5715,by decide⟩ = (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5715_0_0j0
  · exact n5715_0_0j1
  · exact n5715_0_0j2
  · exact n5715_0_0j3
  · exact n5715_0_0j4
  · exact n5715_0_0j5
  · exact n5715_0_0j6
  · exact n5715_0_0j7
  · exact n5715_0_0j8
  · exact n5715_0_0j9
  · exact n5715_0_0j10
private theorem n5716_0_0j0 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t0
private theorem n5716_0_0j1 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t1
private theorem n5716_0_0j2 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t2
private theorem n5716_0_0j3 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t3
private theorem n5716_0_0j5 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t5
private theorem n5716_0_0j6 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5716_0_0v (fun _ => activeSpan129) n5716_0_0t6
private theorem n5716_0_0j7 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t7
private theorem n5716_0_0j8 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t8
private theorem n5716_0_0j9 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5716_0_0v (by simp) n5716_0_0t9
private theorem n5716_0_0j4 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5716_valid endpointValue5717_valid endpointPass5716_4
private theorem n5716_0_0j10 : SpanFeatureComponent (atomOwner ⟨5716,by decide⟩) 129 (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) (⟨146441785,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5716_valid endpointValue5717_valid endpointPass5716_10
theorem atomReplay5716 : Numerics.SpanFeatureBounds (atomOwner ⟨5716,by decide⟩) (atomSpan ⟨5716,by decide⟩) (atomLeft ⟨5716,by decide⟩) (atomRight ⟨5716,by decide⟩) := by
  have hs : atomSpan ⟨5716,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5716,by decide⟩ = (⟨1084738657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5716,by decide⟩ = (⟨146441785,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5716_0_0j0
  · exact n5716_0_0j1
  · exact n5716_0_0j2
  · exact n5716_0_0j3
  · exact n5716_0_0j4
  · exact n5716_0_0j5
  · exact n5716_0_0j6
  · exact n5716_0_0j7
  · exact n5716_0_0j8
  · exact n5716_0_0j9
  · exact n5716_0_0j10
private theorem n5717_0_0j0 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t0
private theorem n5717_0_0j1 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t1
private theorem n5717_0_0j2 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t2
private theorem n5717_0_0j3 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t3
private theorem n5717_0_0j5 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t5
private theorem n5717_0_0j6 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5717_0_0v (fun _ => activeSpan129) n5717_0_0t6
private theorem n5717_0_0j7 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t7
private theorem n5717_0_0j8 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t8
private theorem n5717_0_0j9 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5717_0_0v (by simp) n5717_0_0t9
private theorem n5717_0_0j4 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5717_valid endpointValue5718_valid endpointPass5717_4
private theorem n5717_0_0j10 : SpanFeatureComponent (atomOwner ⟨5717,by decide⟩) 129 (⟨146441785,226492416,by decide,by decide⟩ : ℚ) (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5717_valid endpointValue5718_valid endpointPass5717_10
theorem atomReplay5717 : Numerics.SpanFeatureBounds (atomOwner ⟨5717,by decide⟩) (atomSpan ⟨5717,by decide⟩) (atomLeft ⟨5717,by decide⟩) (atomRight ⟨5717,by decide⟩) := by
  have hs : atomSpan ⟨5717,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5717,by decide⟩ = (⟨146441785,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5717,by decide⟩ = (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5717_0_0j0
  · exact n5717_0_0j1
  · exact n5717_0_0j2
  · exact n5717_0_0j3
  · exact n5717_0_0j4
  · exact n5717_0_0j5
  · exact n5717_0_0j6
  · exact n5717_0_0j7
  · exact n5717_0_0j8
  · exact n5717_0_0j9
  · exact n5717_0_0j10
private theorem n5718_0_0j0 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t0
private theorem n5718_0_0j1 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t1
private theorem n5718_0_0j2 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t2
private theorem n5718_0_0j3 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t3
private theorem n5718_0_0j5 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t5
private theorem n5718_0_0j6 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5718_0_0v (fun _ => activeSpan129) n5718_0_0t6
private theorem n5718_0_0j7 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t7
private theorem n5718_0_0j8 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t8
private theorem n5718_0_0j9 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5718_0_0v (by simp) n5718_0_0t9
private theorem n5718_0_0j4 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5718_valid endpointValue5719_valid endpointPass5718_4
private theorem n5718_0_0j10 : SpanFeatureComponent (atomOwner ⟨5718,by decide⟩) 129 (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) (⟨6621,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5718_valid endpointValue5719_valid endpointPass5718_10
theorem atomReplay5718 : Numerics.SpanFeatureBounds (atomOwner ⟨5718,by decide⟩) (atomSpan ⟨5718,by decide⟩) (atomLeft ⟨5718,by decide⟩) (atomRight ⟨5718,by decide⟩) := by
  have hs : atomSpan ⟨5718,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5718,by decide⟩ = (⟨29288770849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5718,by decide⟩ = (⟨6621,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5718_0_0j0
  · exact n5718_0_0j1
  · exact n5718_0_0j2
  · exact n5718_0_0j3
  · exact n5718_0_0j4
  · exact n5718_0_0j5
  · exact n5718_0_0j6
  · exact n5718_0_0j7
  · exact n5718_0_0j8
  · exact n5718_0_0j9
  · exact n5718_0_0j10
private theorem n5719_0_0j0 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t0
private theorem n5719_0_0j1 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t1
private theorem n5719_0_0j2 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t2
private theorem n5719_0_0j3 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t3
private theorem n5719_0_0j5 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t5
private theorem n5719_0_0j6 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5719_0_0v (fun _ => activeSpan129) n5719_0_0t6
private theorem n5719_0_0j7 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t7
private theorem n5719_0_0j8 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t8
private theorem n5719_0_0j9 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5719_0_0v (by simp) n5719_0_0t9
private theorem n5719_0_0j4 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5719_valid endpointValue5720_valid endpointPass5719_4
private theorem n5719_0_0j10 : SpanFeatureComponent (atomOwner ⟨5719,by decide⟩) 129 (⟨6621,10240,by decide,by decide⟩ : ℚ) (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5719_valid endpointValue5720_valid endpointPass5719_10
theorem atomReplay5719 : Numerics.SpanFeatureBounds (atomOwner ⟨5719,by decide⟩) (atomSpan ⟨5719,by decide⟩) (atomLeft ⟨5719,by decide⟩) (atomRight ⟨5719,by decide⟩) := by
  have hs : atomSpan ⟨5719,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5719,by decide⟩ = (⟨6621,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5719,by decide⟩ = (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5719_0_0j0
  · exact n5719_0_0j1
  · exact n5719_0_0j2
  · exact n5719_0_0j3
  · exact n5719_0_0j4
  · exact n5719_0_0j5
  · exact n5719_0_0j6
  · exact n5719_0_0j7
  · exact n5719_0_0j8
  · exact n5719_0_0j9
  · exact n5719_0_0j10
private theorem n5720_0_0j0 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t0
private theorem n5720_0_0j1 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t1
private theorem n5720_0_0j2 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t2
private theorem n5720_0_0j3 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t3
private theorem n5720_0_0j5 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t5
private theorem n5720_0_0j6 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5720_0_0v (fun _ => activeSpan129) n5720_0_0t6
private theorem n5720_0_0j7 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t7
private theorem n5720_0_0j8 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t8
private theorem n5720_0_0j9 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5720_0_0v (by simp) n5720_0_0t9
private theorem n5720_0_0j4 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5720_valid endpointValue5721_valid endpointPass5720_4
private theorem n5720_0_0j10 : SpanFeatureComponent (atomOwner ⟨5720,by decide⟩) 129 (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5720_valid endpointValue5721_valid endpointPass5720_10
theorem atomReplay5720 : Numerics.SpanFeatureBounds (atomOwner ⟨5720,by decide⟩) (atomSpan ⟨5720,by decide⟩) (atomLeft ⟨5720,by decide⟩) (atomRight ⟨5720,by decide⟩) := by
  have hs : atomSpan ⟨5720,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5720,by decide⟩ = (⟨29289600287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5720,by decide⟩ = (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5720_0_0j0
  · exact n5720_0_0j1
  · exact n5720_0_0j2
  · exact n5720_0_0j3
  · exact n5720_0_0j4
  · exact n5720_0_0j5
  · exact n5720_0_0j6
  · exact n5720_0_0j7
  · exact n5720_0_0j8
  · exact n5720_0_0j9
  · exact n5720_0_0j10
private theorem n5721_0_0j0 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t0
private theorem n5721_0_0j1 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t1
private theorem n5721_0_0j2 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t2
private theorem n5721_0_0j3 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t3
private theorem n5721_0_0j5 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t5
private theorem n5721_0_0j6 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5721_0_0v (fun _ => activeSpan129) n5721_0_0t6
private theorem n5721_0_0j7 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t7
private theorem n5721_0_0j8 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t8
private theorem n5721_0_0j9 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5721_0_0v (by simp) n5721_0_0t9
private theorem n5721_0_0j4 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5721_valid endpointValue5722_valid endpointPass5721_4
private theorem n5721_0_0j10 : SpanFeatureComponent (atomOwner ⟨5721,by decide⟩) 129 (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) (⟨216966163,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5721_valid endpointValue5722_valid endpointPass5721_10
theorem atomReplay5721 : Numerics.SpanFeatureBounds (atomOwner ⟨5721,by decide⟩) (atomSpan ⟨5721,by decide⟩) (atomLeft ⟨5721,by decide⟩) (atomRight ⟨5721,by decide⟩) := by
  have hs : atomSpan ⟨5721,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5721,by decide⟩ = (⟨3661251983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5721,by decide⟩ = (⟨216966163,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5721_0_0j0
  · exact n5721_0_0j1
  · exact n5721_0_0j2
  · exact n5721_0_0j3
  · exact n5721_0_0j4
  · exact n5721_0_0j5
  · exact n5721_0_0j6
  · exact n5721_0_0j7
  · exact n5721_0_0j8
  · exact n5721_0_0j9
  · exact n5721_0_0j10
private theorem n5722_0_0j0 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t0
private theorem n5722_0_0j1 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t1
private theorem n5722_0_0j2 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t2
private theorem n5722_0_0j3 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t3
private theorem n5722_0_0j5 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t5
private theorem n5722_0_0j6 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5722_0_0v (fun _ => activeSpan129) n5722_0_0t6
private theorem n5722_0_0j7 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t7
private theorem n5722_0_0j8 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t8
private theorem n5722_0_0j9 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5722_0_0v (by simp) n5722_0_0t9
private theorem n5722_0_0j4 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5722_valid endpointValue5723_valid endpointPass5722_4
private theorem n5722_0_0j10 : SpanFeatureComponent (atomOwner ⟨5722,by decide⟩) 129 (⟨216966163,335544320,by decide,by decide⟩ : ℚ) (⟨457669511,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5722_valid endpointValue5723_valid endpointPass5722_10
theorem atomReplay5722 : Numerics.SpanFeatureBounds (atomOwner ⟨5722,by decide⟩) (atomSpan ⟨5722,by decide⟩) (atomLeft ⟨5722,by decide⟩) (atomRight ⟨5722,by decide⟩) := by
  have hs : atomSpan ⟨5722,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5722,by decide⟩ = (⟨216966163,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5722,by decide⟩ = (⟨457669511,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5722_0_0j0
  · exact n5722_0_0j1
  · exact n5722_0_0j2
  · exact n5722_0_0j3
  · exact n5722_0_0j4
  · exact n5722_0_0j5
  · exact n5722_0_0j6
  · exact n5722_0_0j7
  · exact n5722_0_0j8
  · exact n5722_0_0j9
  · exact n5722_0_0j10
private theorem n5723_0_0j0 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t0
private theorem n5723_0_0j1 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t1
private theorem n5723_0_0j2 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t2
private theorem n5723_0_0j3 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t3
private theorem n5723_0_0j5 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t5
private theorem n5723_0_0j6 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5723_0_0v (fun _ => activeSpan129) n5723_0_0t6
private theorem n5723_0_0j7 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t7
private theorem n5723_0_0j8 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t8
private theorem n5723_0_0j9 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5723_0_0v (by simp) n5723_0_0t9
private theorem n5723_0_0j4 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5723_valid endpointValue5724_valid endpointPass5723_4
private theorem n5723_0_0j10 : SpanFeatureComponent (atomOwner ⟨5723,by decide⟩) 129 (⟨457669511,707788800,by decide,by decide⟩ : ℚ) (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5723_valid endpointValue5724_valid endpointPass5723_10
theorem atomReplay5723 : Numerics.SpanFeatureBounds (atomOwner ⟨5723,by decide⟩) (atomSpan ⟨5723,by decide⟩) (atomLeft ⟨5723,by decide⟩) (atomRight ⟨5723,by decide⟩) := by
  have hs : atomSpan ⟨5723,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5723,by decide⟩ = (⟨457669511,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5723,by decide⟩ = (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5723_0_0j0
  · exact n5723_0_0j1
  · exact n5723_0_0j2
  · exact n5723_0_0j3
  · exact n5723_0_0j4
  · exact n5723_0_0j5
  · exact n5723_0_0j6
  · exact n5723_0_0j7
  · exact n5723_0_0j8
  · exact n5723_0_0j9
  · exact n5723_0_0j10
private theorem n5724_0_0j0 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t0
private theorem n5724_0_0j1 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t1
private theorem n5724_0_0j2 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t2
private theorem n5724_0_0j3 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t3
private theorem n5724_0_0j5 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t5
private theorem n5724_0_0j6 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5724_0_0v (fun _ => activeSpan129) n5724_0_0t6
private theorem n5724_0_0j7 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t7
private theorem n5724_0_0j8 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t8
private theorem n5724_0_0j9 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5724_0_0v (by simp) n5724_0_0t9
private theorem n5724_0_0j4 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5724_valid endpointValue5725_valid endpointPass5724_4
private theorem n5724_0_0j10 : SpanFeatureComponent (atomOwner ⟨5724,by decide⟩) 129 (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) (⟨135609647,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5724_valid endpointValue5725_valid endpointPass5724_10
theorem atomReplay5724 : Numerics.SpanFeatureBounds (atomOwner ⟨5724,by decide⟩) (atomSpan ⟨5724,by decide⟩) (atomLeft ⟨5724,by decide⟩) (atomRight ⟨5724,by decide⟩) := by
  have hs : atomSpan ⟨5724,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5724,by decide⟩ = (⟨5858253191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5724,by decide⟩ = (⟨135609647,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5724_0_0j0
  · exact n5724_0_0j1
  · exact n5724_0_0j2
  · exact n5724_0_0j3
  · exact n5724_0_0j4
  · exact n5724_0_0j5
  · exact n5724_0_0j6
  · exact n5724_0_0j7
  · exact n5724_0_0j8
  · exact n5724_0_0j9
  · exact n5724_0_0j10
private theorem n5725_0_0j0 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t0
private theorem n5725_0_0j1 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t1
private theorem n5725_0_0j2 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t2
private theorem n5725_0_0j3 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t3
private theorem n5725_0_0j5 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t5
private theorem n5725_0_0j6 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5725_0_0v (fun _ => activeSpan129) n5725_0_0t6
private theorem n5725_0_0j7 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t7
private theorem n5725_0_0j8 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t8
private theorem n5725_0_0j9 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5725_0_0v (by simp) n5725_0_0t9
private theorem n5725_0_0j4 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5725_valid endpointValue5726_valid endpointPass5725_4
private theorem n5725_0_0j10 : SpanFeatureComponent (atomOwner ⟨5725,by decide⟩) 129 (⟨135609647,209715200,by decide,by decide⟩ : ℚ) (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5725_valid endpointValue5726_valid endpointPass5725_10
theorem atomReplay5725 : Numerics.SpanFeatureBounds (atomOwner ⟨5725,by decide⟩) (atomSpan ⟨5725,by decide⟩) (atomLeft ⟨5725,by decide⟩) (atomRight ⟨5725,by decide⟩) := by
  have hs : atomSpan ⟨5725,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5725,by decide⟩ = (⟨135609647,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5725,by decide⟩ = (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5725_0_0j0
  · exact n5725_0_0j1
  · exact n5725_0_0j2
  · exact n5725_0_0j3
  · exact n5725_0_0j4
  · exact n5725_0_0j5
  · exact n5725_0_0j6
  · exact n5725_0_0j7
  · exact n5725_0_0j8
  · exact n5725_0_0j9
  · exact n5725_0_0j10
private theorem n5726_0_0j0 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t0
private theorem n5726_0_0j1 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t1
private theorem n5726_0_0j2 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t2
private theorem n5726_0_0j3 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t3
private theorem n5726_0_0j5 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t5
private theorem n5726_0_0j6 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5726_0_0v (fun _ => activeSpan129) n5726_0_0t6
private theorem n5726_0_0j7 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t7
private theorem n5726_0_0j8 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t8
private theorem n5726_0_0j9 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5726_0_0v (by simp) n5726_0_0t9
private theorem n5726_0_0j4 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5726_valid endpointValue5727_valid endpointPass5726_4
private theorem n5726_0_0j10 : SpanFeatureComponent (atomOwner ⟨5726,by decide⟩) 129 (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) (⟨11442391,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5726_valid endpointValue5727_valid endpointPass5726_10
theorem atomReplay5726 : Numerics.SpanFeatureBounds (atomOwner ⟨5726,by decide⟩) (atomSpan ⟨5726,by decide⟩) (atomLeft ⟨5726,by decide⟩) (atomRight ⟨5726,by decide⟩) := by
  have hs : atomSpan ⟨5726,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5726,by decide⟩ = (⟨29292102089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5726,by decide⟩ = (⟨11442391,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5726_0_0j0
  · exact n5726_0_0j1
  · exact n5726_0_0j2
  · exact n5726_0_0j3
  · exact n5726_0_0j4
  · exact n5726_0_0j5
  · exact n5726_0_0j6
  · exact n5726_0_0j7
  · exact n5726_0_0j8
  · exact n5726_0_0j9
  · exact n5726_0_0j10
private theorem n5727_0_0j0 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t0
private theorem n5727_0_0j1 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t1
private theorem n5727_0_0j2 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t2
private theorem n5727_0_0j3 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t3
private theorem n5727_0_0j5 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t5
private theorem n5727_0_0j6 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5727_0_0v (fun _ => activeSpan129) n5727_0_0t6
private theorem n5727_0_0j7 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t7
private theorem n5727_0_0j8 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t8
private theorem n5727_0_0j9 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5727_0_0v (by simp) n5727_0_0t9
private theorem n5727_0_0j4 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5727_valid endpointValue5728_valid endpointPass5727_4
private theorem n5727_0_0j10 : SpanFeatureComponent (atomOwner ⟨5727,by decide⟩) 129 (⟨11442391,17694720,by decide,by decide⟩ : ℚ) (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5727_valid endpointValue5728_valid endpointPass5727_10
theorem atomReplay5727 : Numerics.SpanFeatureBounds (atomOwner ⟨5727,by decide⟩) (atomSpan ⟨5727,by decide⟩) (atomLeft ⟨5727,by decide⟩) (atomRight ⟨5727,by decide⟩) := by
  have hs : atomSpan ⟨5727,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5727,by decide⟩ = (⟨11442391,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5727,by decide⟩ = (⟨1084923717,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5727_0_0j0
  · exact n5727_0_0j1
  · exact n5727_0_0j2
  · exact n5727_0_0j3
  · exact n5727_0_0j4
  · exact n5727_0_0j5
  · exact n5727_0_0j6
  · exact n5727_0_0j7
  · exact n5727_0_0j8
  · exact n5727_0_0j9
  · exact n5727_0_0j10

theorem replayPart178 : CoversIndices AtomReplayed 5696 5728 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5696 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5696
  · intro h
    exact atomReplay5697
  · intro h
    exact atomReplay5698
  · intro h
    exact atomReplay5699
  · intro h
    exact atomReplay5700
  · intro h
    exact atomReplay5701
  · intro h
    exact atomReplay5702
  · intro h
    exact atomReplay5703
  · intro h
    exact atomReplay5704
  · intro h
    exact atomReplay5705
  · intro h
    exact atomReplay5706
  · intro h
    exact atomReplay5707
  · intro h
    exact atomReplay5708
  · intro h
    exact atomReplay5709
  · intro h
    exact atomReplay5710
  · intro h
    exact atomReplay5711
  · intro h
    exact atomReplay5712
  · intro h
    exact atomReplay5713
  · intro h
    exact atomReplay5714
  · intro h
    exact atomReplay5715
  · intro h
    exact atomReplay5716
  · intro h
    exact atomReplay5717
  · intro h
    exact atomReplay5718
  · intro h
    exact atomReplay5719
  · intro h
    exact atomReplay5720
  · intro h
    exact atomReplay5721
  · intro h
    exact atomReplay5722
  · intro h
    exact atomReplay5723
  · intro h
    exact atomReplay5724
  · intro h
    exact atomReplay5725
  · intro h
    exact atomReplay5726
  · intro h
    exact atomReplay5727
end Frankl.CertificateFeature
