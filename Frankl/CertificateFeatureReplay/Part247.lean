import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part247
import Frankl.CertificateFeatureReplay.Part245
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7904_0_0j0 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t0
private theorem n7904_0_0j1 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t1
private theorem n7904_0_0j2 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t2
private theorem n7904_0_0j3 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t3
private theorem n7904_0_0j5 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t5
private theorem n7904_0_0j6 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7904_0_0v (fun _ => activeSpan132) n7904_0_0t6
private theorem n7904_0_0j7 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t7
private theorem n7904_0_0j8 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t8
private theorem n7904_0_0j9 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7904_0_0v (by simp) n7904_0_0t9
private theorem n7904_0_0j4 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7904_valid endpointValue7905_valid endpointPass7904_4
private theorem n7904_0_0j10 : SpanFeatureComponent (atomOwner ⟨7904,by decide⟩) 132 (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) (⟨5572941,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7904_valid endpointValue7905_valid endpointPass7904_10
theorem atomReplay7904 : Numerics.SpanFeatureBounds (atomOwner ⟨7904,by decide⟩) (atomSpan ⟨7904,by decide⟩) (atomLeft ⟨7904,by decide⟩) (atomRight ⟨7904,by decide⟩) := by
  have hs : atomSpan ⟨7904,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7904,by decide⟩ = (⟨30093570703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7904,by decide⟩ = (⟨5572941,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7904_0_0j0
  · exact n7904_0_0j1
  · exact n7904_0_0j2
  · exact n7904_0_0j3
  · exact n7904_0_0j4
  · exact n7904_0_0j5
  · exact n7904_0_0j6
  · exact n7904_0_0j7
  · exact n7904_0_0j8
  · exact n7904_0_0j9
  · exact n7904_0_0j10
private theorem n7905_0_0j0 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t0
private theorem n7905_0_0j1 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t1
private theorem n7905_0_0j2 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t2
private theorem n7905_0_0j3 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t3
private theorem n7905_0_0j5 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t5
private theorem n7905_0_0j6 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7905_0_0v (fun _ => activeSpan132) n7905_0_0t6
private theorem n7905_0_0j7 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t7
private theorem n7905_0_0j8 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t8
private theorem n7905_0_0j9 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7905_0_0v (by simp) n7905_0_0t9
private theorem n7905_0_0j4 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7905_valid endpointValue7906_valid endpointPass7905_4
private theorem n7905_0_0j10 : SpanFeatureComponent (atomOwner ⟨7905,by decide⟩) 132 (⟨5572941,8388608,by decide,by decide⟩ : ℚ) (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7905_valid endpointValue7906_valid endpointPass7905_10
theorem atomReplay7905 : Numerics.SpanFeatureBounds (atomOwner ⟨7905,by decide⟩) (atomSpan ⟨7905,by decide⟩) (atomLeft ⟨7905,by decide⟩) (atomRight ⟨7905,by decide⟩) := by
  have hs : atomSpan ⟨7905,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7905,by decide⟩ = (⟨5572941,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7905,by decide⟩ = (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7905_0_0j0
  · exact n7905_0_0j1
  · exact n7905_0_0j2
  · exact n7905_0_0j3
  · exact n7905_0_0j4
  · exact n7905_0_0j5
  · exact n7905_0_0j6
  · exact n7905_0_0j7
  · exact n7905_0_0j8
  · exact n7905_0_0j9
  · exact n7905_0_0j10
private theorem n7906_0_0j0 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t0
private theorem n7906_0_0j1 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t1
private theorem n7906_0_0j2 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t2
private theorem n7906_0_0j3 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t3
private theorem n7906_0_0j5 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t5
private theorem n7906_0_0j6 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7906_0_0v (fun _ => activeSpan132) n7906_0_0t6
private theorem n7906_0_0j7 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t7
private theorem n7906_0_0j8 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t8
private theorem n7906_0_0j9 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7906_0_0v (by simp) n7906_0_0t9
private theorem n7906_0_0j4 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7906_valid endpointValue7907_valid endpointPass7906_4
private theorem n7906_0_0j10 : SpanFeatureComponent (atomOwner ⟨7906,by decide⟩) 132 (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) (⟨470226547,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7906_valid endpointValue7907_valid endpointPass7906_10
theorem atomReplay7906 : Numerics.SpanFeatureBounds (atomOwner ⟨7906,by decide⟩) (atomSpan ⟨7906,by decide⟩) (atomLeft ⟨7906,by decide⟩) (atomRight ⟨7906,by decide⟩) := by
  have hs : atomSpan ⟨7906,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7906,by decide⟩ = (⟨30094190837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7906,by decide⟩ = (⟨470226547,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7906_0_0j0
  · exact n7906_0_0j1
  · exact n7906_0_0j2
  · exact n7906_0_0j3
  · exact n7906_0_0j4
  · exact n7906_0_0j5
  · exact n7906_0_0j6
  · exact n7906_0_0j7
  · exact n7906_0_0j8
  · exact n7906_0_0j9
  · exact n7906_0_0j10
private theorem n7907_0_0j0 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t0
private theorem n7907_0_0j1 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t1
private theorem n7907_0_0j2 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t2
private theorem n7907_0_0j3 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t3
private theorem n7907_0_0j5 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t5
private theorem n7907_0_0j6 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7907_0_0v (fun _ => activeSpan132) n7907_0_0t6
private theorem n7907_0_0j7 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t7
private theorem n7907_0_0j8 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t8
private theorem n7907_0_0j9 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7907_0_0v (by simp) n7907_0_0t9
private theorem n7907_0_0j4 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7907_valid endpointValue7908_valid endpointPass7907_4
private theorem n7907_0_0j10 : SpanFeatureComponent (atomOwner ⟨7907,by decide⟩) 132 (⟨470226547,707788800,by decide,by decide⟩ : ℚ) (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7907_valid endpointValue7908_valid endpointPass7907_10
theorem atomReplay7907 : Numerics.SpanFeatureBounds (atomOwner ⟨7907,by decide⟩) (atomSpan ⟨7907,by decide⟩) (atomLeft ⟨7907,by decide⟩) (atomRight ⟨7907,by decide⟩) := by
  have hs : atomSpan ⟨7907,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7907,by decide⟩ = (⟨470226547,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7907,by decide⟩ = (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7907_0_0j0
  · exact n7907_0_0j1
  · exact n7907_0_0j2
  · exact n7907_0_0j3
  · exact n7907_0_0j4
  · exact n7907_0_0j5
  · exact n7907_0_0j6
  · exact n7907_0_0j7
  · exact n7907_0_0j8
  · exact n7907_0_0j9
  · exact n7907_0_0j10
private theorem n7908_0_0j0 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t0
private theorem n7908_0_0j1 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t1
private theorem n7908_0_0j2 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t2
private theorem n7908_0_0j3 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t3
private theorem n7908_0_0j5 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t5
private theorem n7908_0_0j6 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7908_0_0v (fun _ => activeSpan132) n7908_0_0t6
private theorem n7908_0_0j7 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t7
private theorem n7908_0_0j8 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t8
private theorem n7908_0_0j9 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7908_0_0v (by simp) n7908_0_0t9
private theorem n7908_0_0j4 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7908_valid endpointValue7909_valid endpointPass7908_4
private theorem n7908_0_0j10 : SpanFeatureComponent (atomOwner ⟨7908,by decide⟩) 132 (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7908_valid endpointValue7909_valid endpointPass7908_10
theorem atomReplay7908 : Numerics.SpanFeatureBounds (atomOwner ⟨7908,by decide⟩) (atomSpan ⟨7908,by decide⟩) (atomLeft ⟨7908,by decide⟩) (atomRight ⟨7908,by decide⟩) := by
  have hs : atomSpan ⟨7908,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7908,by decide⟩ = (⟨1114622441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7908,by decide⟩ = (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7908_0_0j0
  · exact n7908_0_0j1
  · exact n7908_0_0j2
  · exact n7908_0_0j3
  · exact n7908_0_0j4
  · exact n7908_0_0j5
  · exact n7908_0_0j6
  · exact n7908_0_0j7
  · exact n7908_0_0j8
  · exact n7908_0_0j9
  · exact n7908_0_0j10
private theorem n7909_0_0j0 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t0
private theorem n7909_0_0j1 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t1
private theorem n7909_0_0j2 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t2
private theorem n7909_0_0j3 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t3
private theorem n7909_0_0j5 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t5
private theorem n7909_0_0j6 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7909_0_0v (fun _ => activeSpan132) n7909_0_0t6
private theorem n7909_0_0j7 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t7
private theorem n7909_0_0j8 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t8
private theorem n7909_0_0j9 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7909_0_0v (by simp) n7909_0_0t9
private theorem n7909_0_0j4 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7909_valid endpointValue7910_valid endpointPass7909_4
private theorem n7909_0_0j10 : SpanFeatureComponent (atomOwner ⟨7909,by decide⟩) 132 (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7909_valid endpointValue7910_valid endpointPass7909_10
theorem atomReplay7909 : Numerics.SpanFeatureBounds (atomOwner ⟨7909,by decide⟩) (atomSpan ⟨7909,by decide⟩) (atomLeft ⟨7909,by decide⟩) (atomRight ⟨7909,by decide⟩) := by
  have hs : atomSpan ⟨7909,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7909,by decide⟩ = (⟨3761888941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7909,by decide⟩ = (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7909_0_0j0
  · exact n7909_0_0j1
  · exact n7909_0_0j2
  · exact n7909_0_0j3
  · exact n7909_0_0j4
  · exact n7909_0_0j5
  · exact n7909_0_0j6
  · exact n7909_0_0j7
  · exact n7909_0_0j8
  · exact n7909_0_0j9
  · exact n7909_0_0j10
private theorem n7910_0_0j0 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t0
private theorem n7910_0_0j1 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t1
private theorem n7910_0_0j2 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t2
private theorem n7910_0_0j3 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t3
private theorem n7910_0_0j5 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t5
private theorem n7910_0_0j6 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7910_0_0v (fun _ => activeSpan132) n7910_0_0t6
private theorem n7910_0_0j7 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t7
private theorem n7910_0_0j8 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t8
private theorem n7910_0_0j9 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7910_0_0v (by simp) n7910_0_0t9
private theorem n7910_0_0j4 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7910_valid endpointValue7911_valid endpointPass7910_4
private theorem n7910_0_0j10 : SpanFeatureComponent (atomOwner ⟨7910,by decide⟩) 132 (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) (⟨2177063,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7910_valid endpointValue7911_valid endpointPass7910_10
theorem atomReplay7910 : Numerics.SpanFeatureBounds (atomOwner ⟨7910,by decide⟩) (atomSpan ⟨7910,by decide⟩) (atomLeft ⟨7910,by decide⟩) (atomRight ⟨7910,by decide⟩) := by
  have hs : atomSpan ⟨7910,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7910,by decide⟩ = (⟨6019083173,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7910,by decide⟩ = (⟨2177063,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7910_0_0j0
  · exact n7910_0_0j1
  · exact n7910_0_0j2
  · exact n7910_0_0j3
  · exact n7910_0_0j4
  · exact n7910_0_0j5
  · exact n7910_0_0j6
  · exact n7910_0_0j7
  · exact n7910_0_0j8
  · exact n7910_0_0j9
  · exact n7910_0_0j10
private theorem n7911_0_0j0 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t0
private theorem n7911_0_0j1 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t1
private theorem n7911_0_0j2 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t2
private theorem n7911_0_0j3 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t3
private theorem n7911_0_0j5 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t5
private theorem n7911_0_0j6 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7911_0_0v (fun _ => activeSpan132) n7911_0_0t6
private theorem n7911_0_0j7 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t7
private theorem n7911_0_0j8 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t8
private theorem n7911_0_0j9 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7911_0_0v (by simp) n7911_0_0t9
private theorem n7911_0_0j4 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7911_valid endpointValue7912_valid endpointPass7911_4
private theorem n7911_0_0j10 : SpanFeatureComponent (atomOwner ⟨7911,by decide⟩) 132 (⟨2177063,3276800,by decide,by decide⟩ : ℚ) (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7911_valid endpointValue7912_valid endpointPass7911_10
theorem atomReplay7911 : Numerics.SpanFeatureBounds (atomOwner ⟨7911,by decide⟩) (atomSpan ⟨7911,by decide⟩) (atomLeft ⟨7911,by decide⟩) (atomRight ⟨7911,by decide⟩) := by
  have hs : atomSpan ⟨7911,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7911,by decide⟩ = (⟨2177063,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7911,by decide⟩ = (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7911_0_0j0
  · exact n7911_0_0j1
  · exact n7911_0_0j2
  · exact n7911_0_0j3
  · exact n7911_0_0j4
  · exact n7911_0_0j5
  · exact n7911_0_0j6
  · exact n7911_0_0j7
  · exact n7911_0_0j8
  · exact n7911_0_0j9
  · exact n7911_0_0j10
private theorem n7912_0_0j0 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t0
private theorem n7912_0_0j1 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t1
private theorem n7912_0_0j2 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t2
private theorem n7912_0_0j3 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t3
private theorem n7912_0_0j5 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t5
private theorem n7912_0_0j6 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7912_0_0v (fun _ => activeSpan132) n7912_0_0t6
private theorem n7912_0_0j7 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t7
private theorem n7912_0_0j8 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t8
private theorem n7912_0_0j9 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7912_0_0v (by simp) n7912_0_0t9
private theorem n7912_0_0j4 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7912_valid endpointValue7913_valid endpointPass7912_4
private theorem n7912_0_0j10 : SpanFeatureComponent (atomOwner ⟨7912,by decide⟩) 132 (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7912_valid endpointValue7913_valid endpointPass7912_10
theorem atomReplay7912 : Numerics.SpanFeatureBounds (atomOwner ⟨7912,by decide⟩) (atomSpan ⟨7912,by decide⟩) (atomLeft ⟨7912,by decide⟩) (atomRight ⟨7912,by decide⟩) := by
  have hs : atomSpan ⟨7912,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7912,by decide⟩ = (⟨30096020663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7912,by decide⟩ = (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7912_0_0j0
  · exact n7912_0_0j1
  · exact n7912_0_0j2
  · exact n7912_0_0j3
  · exact n7912_0_0j4
  · exact n7912_0_0j5
  · exact n7912_0_0j6
  · exact n7912_0_0j7
  · exact n7912_0_0j8
  · exact n7912_0_0j9
  · exact n7912_0_0j10
private theorem n7913_0_0j0 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t0
private theorem n7913_0_0j1 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t1
private theorem n7913_0_0j2 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t2
private theorem n7913_0_0j3 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t3
private theorem n7913_0_0j5 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t5
private theorem n7913_0_0j6 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7913_0_0v (fun _ => activeSpan132) n7913_0_0t6
private theorem n7913_0_0j7 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t7
private theorem n7913_0_0j8 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t8
private theorem n7913_0_0j9 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7913_0_0v (by simp) n7913_0_0t9
private theorem n7913_0_0j4 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7913_valid endpointValue7914_valid endpointPass7913_4
private theorem n7913_0_0j10 : SpanFeatureComponent (atomOwner ⟨7913,by decide⟩) 132 (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7913_valid endpointValue7914_valid endpointPass7913_10
theorem atomReplay7913 : Numerics.SpanFeatureBounds (atomOwner ⟨7913,by decide⟩) (atomSpan ⟨7913,by decide⟩) (atomLeft ⟨7913,by decide⟩) (atomRight ⟨7913,by decide⟩) := by
  have hs : atomSpan ⟨7913,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7913,by decide⟩ = (⟨3762040139,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7913,by decide⟩ = (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7913_0_0j0
  · exact n7913_0_0j1
  · exact n7913_0_0j2
  · exact n7913_0_0j3
  · exact n7913_0_0j4
  · exact n7913_0_0j5
  · exact n7913_0_0j6
  · exact n7913_0_0j7
  · exact n7913_0_0j8
  · exact n7913_0_0j9
  · exact n7913_0_0j10
private theorem n7914_0_0j0 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t0
private theorem n7914_0_0j1 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t1
private theorem n7914_0_0j2 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t2
private theorem n7914_0_0j3 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t3
private theorem n7914_0_0j5 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t5
private theorem n7914_0_0j6 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7914_0_0v (fun _ => activeSpan132) n7914_0_0t6
private theorem n7914_0_0j7 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t7
private theorem n7914_0_0j8 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t8
private theorem n7914_0_0j9 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7914_0_0v (by simp) n7914_0_0t9
private theorem n7914_0_0j4 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7914_valid endpointValue7915_valid endpointPass7914_4
private theorem n7914_0_0j10 : SpanFeatureComponent (atomOwner ⟨7914,by decide⟩) 132 (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) (⟨94052869,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7914_valid endpointValue7915_valid endpointPass7914_10
theorem atomReplay7914 : Numerics.SpanFeatureBounds (atomOwner ⟨7914,by decide⟩) (atomSpan ⟨7914,by decide⟩) (atomLeft ⟨7914,by decide⟩) (atomRight ⟨7914,by decide⟩) := by
  have hs : atomSpan ⟨7914,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7914,by decide⟩ = (⟨1114689639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7914,by decide⟩ = (⟨94052869,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7914_0_0j0
  · exact n7914_0_0j1
  · exact n7914_0_0j2
  · exact n7914_0_0j3
  · exact n7914_0_0j4
  · exact n7914_0_0j5
  · exact n7914_0_0j6
  · exact n7914_0_0j7
  · exact n7914_0_0j8
  · exact n7914_0_0j9
  · exact n7914_0_0j10
private theorem n7915_0_0j0 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t0
private theorem n7915_0_0j1 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t1
private theorem n7915_0_0j2 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t2
private theorem n7915_0_0j3 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t3
private theorem n7915_0_0j5 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t5
private theorem n7915_0_0j6 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7915_0_0v (fun _ => activeSpan132) n7915_0_0t6
private theorem n7915_0_0j7 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t7
private theorem n7915_0_0j8 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t8
private theorem n7915_0_0j9 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7915_0_0v (by simp) n7915_0_0t9
private theorem n7915_0_0j4 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7915_valid endpointValue7916_valid endpointPass7915_4
private theorem n7915_0_0j10 : SpanFeatureComponent (atomOwner ⟨7915,by decide⟩) 132 (⟨94052869,141557760,by decide,by decide⟩ : ℚ) (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7915_valid endpointValue7916_valid endpointPass7915_10
theorem atomReplay7915 : Numerics.SpanFeatureBounds (atomOwner ⟨7915,by decide⟩) (atomSpan ⟨7915,by decide⟩) (atomLeft ⟨7915,by decide⟩) (atomRight ⟨7915,by decide⟩) := by
  have hs : atomSpan ⟨7915,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7915,by decide⟩ = (⟨94052869,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7915,by decide⟩ = (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7915_0_0j0
  · exact n7915_0_0j1
  · exact n7915_0_0j2
  · exact n7915_0_0j3
  · exact n7915_0_0j4
  · exact n7915_0_0j5
  · exact n7915_0_0j6
  · exact n7915_0_0j7
  · exact n7915_0_0j8
  · exact n7915_0_0j9
  · exact n7915_0_0j10
private theorem n7916_0_0j0 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t0
private theorem n7916_0_0j1 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t1
private theorem n7916_0_0j2 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t2
private theorem n7916_0_0j3 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t3
private theorem n7916_0_0j5 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t5
private theorem n7916_0_0j6 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7916_0_0v (fun _ => activeSpan132) n7916_0_0t6
private theorem n7916_0_0j7 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t7
private theorem n7916_0_0j8 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t8
private theorem n7916_0_0j9 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7916_0_0v (by simp) n7916_0_0t9
private theorem n7916_0_0j4 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7916_valid endpointValue7917_valid endpointPass7916_4
private theorem n7916_0_0j10 : SpanFeatureComponent (atomOwner ⟨7916,by decide⟩) 132 (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) (⟨139340323,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7916_valid endpointValue7917_valid endpointPass7916_10
theorem atomReplay7916 : Numerics.SpanFeatureBounds (atomOwner ⟨7916,by decide⟩) (atomSpan ⟨7916,by decide⟩) (atomLeft ⟨7916,by decide⟩) (atomRight ⟨7916,by decide⟩) := by
  have hs : atomSpan ⟨7916,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7916,by decide⟩ = (⟨30097214587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7916,by decide⟩ = (⟨139340323,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7916_0_0j0
  · exact n7916_0_0j1
  · exact n7916_0_0j2
  · exact n7916_0_0j3
  · exact n7916_0_0j4
  · exact n7916_0_0j5
  · exact n7916_0_0j6
  · exact n7916_0_0j7
  · exact n7916_0_0j8
  · exact n7916_0_0j9
  · exact n7916_0_0j10
private theorem n7917_0_0j0 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t0
private theorem n7917_0_0j1 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t1
private theorem n7917_0_0j2 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t2
private theorem n7917_0_0j3 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t3
private theorem n7917_0_0j5 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t5
private theorem n7917_0_0j6 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7917_0_0v (fun _ => activeSpan132) n7917_0_0t6
private theorem n7917_0_0j7 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t7
private theorem n7917_0_0j8 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t8
private theorem n7917_0_0j9 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7917_0_0v (by simp) n7917_0_0t9
private theorem n7917_0_0j4 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7917_valid endpointValue7918_valid endpointPass7917_4
private theorem n7917_0_0j10 : SpanFeatureComponent (atomOwner ⟨7917,by decide⟩) 132 (⟨139340323,209715200,by decide,by decide⟩ : ℚ) (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7917_valid endpointValue7918_valid endpointPass7917_10
theorem atomReplay7917 : Numerics.SpanFeatureBounds (atomOwner ⟨7917,by decide⟩) (atomSpan ⟨7917,by decide⟩) (atomLeft ⟨7917,by decide⟩) (atomRight ⟨7917,by decide⟩) := by
  have hs : atomSpan ⟨7917,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7917,by decide⟩ = (⟨139340323,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7917,by decide⟩ = (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7917_0_0j0
  · exact n7917_0_0j1
  · exact n7917_0_0j2
  · exact n7917_0_0j3
  · exact n7917_0_0j4
  · exact n7917_0_0j5
  · exact n7917_0_0j6
  · exact n7917_0_0j7
  · exact n7917_0_0j8
  · exact n7917_0_0j9
  · exact n7917_0_0j10
private theorem n7918_0_0j0 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t0
private theorem n7918_0_0j1 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t1
private theorem n7918_0_0j2 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t2
private theorem n7918_0_0j3 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t3
private theorem n7918_0_0j5 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t5
private theorem n7918_0_0j6 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7918_0_0v (fun _ => activeSpan132) n7918_0_0t6
private theorem n7918_0_0j7 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t7
private theorem n7918_0_0j8 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t8
private theorem n7918_0_0j9 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7918_0_0v (by simp) n7918_0_0t9
private theorem n7918_0_0j4 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7918_valid endpointValue7919_valid endpointPass7918_4
private theorem n7918_0_0j10 : SpanFeatureComponent (atomOwner ⟨7918,by decide⟩) 132 (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) (⟨918521,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7918_valid endpointValue7919_valid endpointPass7918_10
theorem atomReplay7918 : Numerics.SpanFeatureBounds (atomOwner ⟨7918,by decide⟩) (atomSpan ⟨7918,by decide⟩) (atomLeft ⟨7918,by decide⟩) (atomRight ⟨7918,by decide⟩) := by
  have hs : atomSpan ⟨7918,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7918,by decide⟩ = (⟨30097803617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7918,by decide⟩ = (⟨918521,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7918_0_0j0
  · exact n7918_0_0j1
  · exact n7918_0_0j2
  · exact n7918_0_0j3
  · exact n7918_0_0j4
  · exact n7918_0_0j5
  · exact n7918_0_0j6
  · exact n7918_0_0j7
  · exact n7918_0_0j8
  · exact n7918_0_0j9
  · exact n7918_0_0j10
private theorem n7919_0_0j0 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t0
private theorem n7919_0_0j1 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t1
private theorem n7919_0_0j2 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t2
private theorem n7919_0_0j3 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t3
private theorem n7919_0_0j5 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t5
private theorem n7919_0_0j6 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7919_0_0v (fun _ => activeSpan132) n7919_0_0t6
private theorem n7919_0_0j7 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t7
private theorem n7919_0_0j8 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t8
private theorem n7919_0_0j9 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7919_0_0v (by simp) n7919_0_0t9
private theorem n7919_0_0j4 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7919_valid endpointValue7920_valid endpointPass7919_4
private theorem n7919_0_0j10 : SpanFeatureComponent (atomOwner ⟨7919,by decide⟩) 132 (⟨918521,1382400,by decide,by decide⟩ : ℚ) (⟨222951017,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7919_valid endpointValue7920_valid endpointPass7919_10
theorem atomReplay7919 : Numerics.SpanFeatureBounds (atomOwner ⟨7919,by decide⟩) (atomSpan ⟨7919,by decide⟩) (atomLeft ⟨7919,by decide⟩) (atomRight ⟨7919,by decide⟩) := by
  have hs : atomSpan ⟨7919,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7919,by decide⟩ = (⟨918521,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7919,by decide⟩ = (⟨222951017,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7919_0_0j0
  · exact n7919_0_0j1
  · exact n7919_0_0j2
  · exact n7919_0_0j3
  · exact n7919_0_0j4
  · exact n7919_0_0j5
  · exact n7919_0_0j6
  · exact n7919_0_0j7
  · exact n7919_0_0j8
  · exact n7919_0_0j9
  · exact n7919_0_0j10
private theorem n7920_0_0j0 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t0
private theorem n7920_0_0j1 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t1
private theorem n7920_0_0j2 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t2
private theorem n7920_0_0j3 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t3
private theorem n7920_0_0j5 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t5
private theorem n7920_0_0j6 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7920_0_0v (fun _ => activeSpan132) n7920_0_0t6
private theorem n7920_0_0j7 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t7
private theorem n7920_0_0j8 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t8
private theorem n7920_0_0j9 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7920_0_0v (by simp) n7920_0_0t9
private theorem n7920_0_0j4 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7920_valid endpointValue7921_valid endpointPass7920_4
private theorem n7920_0_0j10 : SpanFeatureComponent (atomOwner ⟨7920,by decide⟩) 132 (⟨222951017,335544320,by decide,by decide⟩ : ℚ) (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7920_valid endpointValue7921_valid endpointPass7920_10
theorem atomReplay7920 : Numerics.SpanFeatureBounds (atomOwner ⟨7920,by decide⟩) (atomSpan ⟨7920,by decide⟩) (atomLeft ⟨7920,by decide⟩) (atomRight ⟨7920,by decide⟩) := by
  have hs : atomSpan ⟨7920,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7920,by decide⟩ = (⟨222951017,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7920,by decide⟩ = (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7920_0_0j0
  · exact n7920_0_0j1
  · exact n7920_0_0j2
  · exact n7920_0_0j3
  · exact n7920_0_0j4
  · exact n7920_0_0j5
  · exact n7920_0_0j6
  · exact n7920_0_0j7
  · exact n7920_0_0j8
  · exact n7920_0_0j9
  · exact n7920_0_0j10
private theorem n7921_0_0j0 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t0
private theorem n7921_0_0j1 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t1
private theorem n7921_0_0j2 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t2
private theorem n7921_0_0j3 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t3
private theorem n7921_0_0j5 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t5
private theorem n7921_0_0j6 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7921_0_0v (fun _ => activeSpan132) n7921_0_0t6
private theorem n7921_0_0j7 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t7
private theorem n7921_0_0j8 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t8
private theorem n7921_0_0j9 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7921_0_0v (by simp) n7921_0_0t9
private theorem n7921_0_0j4 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7921_valid endpointValue7922_valid endpointPass7921_4
private theorem n7921_0_0j10 : SpanFeatureComponent (atomOwner ⟨7921,by decide⟩) 132 (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) (⟨17418549,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7921_valid endpointValue7922_valid endpointPass7921_10
theorem atomReplay7921 : Numerics.SpanFeatureBounds (atomOwner ⟨7921,by decide⟩) (atomSpan ⟨7921,by decide⟩) (atomLeft ⟨7921,by decide⟩) (atomRight ⟨7921,by decide⟩) := by
  have hs : atomSpan ⟨7921,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7921,by decide⟩ = (⟨3762334639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7921,by decide⟩ = (⟨17418549,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7921_0_0j0
  · exact n7921_0_0j1
  · exact n7921_0_0j2
  · exact n7921_0_0j3
  · exact n7921_0_0j4
  · exact n7921_0_0j5
  · exact n7921_0_0j6
  · exact n7921_0_0j7
  · exact n7921_0_0j8
  · exact n7921_0_0j9
  · exact n7921_0_0j10
private theorem n7922_0_0j0 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t0
private theorem n7922_0_0j1 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t1
private theorem n7922_0_0j2 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t2
private theorem n7922_0_0j3 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t3
private theorem n7922_0_0j5 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t5
private theorem n7922_0_0j6 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7922_0_0v (fun _ => activeSpan132) n7922_0_0t6
private theorem n7922_0_0j7 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t7
private theorem n7922_0_0j8 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t8
private theorem n7922_0_0j9 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7922_0_0v (by simp) n7922_0_0t9
private theorem n7922_0_0j4 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7922_valid endpointValue7923_valid endpointPass7922_4
private theorem n7922_0_0j10 : SpanFeatureComponent (atomOwner ⟨7922,by decide⟩) 132 (⟨17418549,26214400,by decide,by decide⟩ : ℚ) (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7922_valid endpointValue7923_valid endpointPass7922_10
theorem atomReplay7922 : Numerics.SpanFeatureBounds (atomOwner ⟨7922,by decide⟩) (atomSpan ⟨7922,by decide⟩) (atomLeft ⟨7922,by decide⟩) (atomRight ⟨7922,by decide⟩) := by
  have hs : atomSpan ⟨7922,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7922,by decide⟩ = (⟨17418549,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7922,by decide⟩ = (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7922_0_0j0
  · exact n7922_0_0j1
  · exact n7922_0_0j2
  · exact n7922_0_0j3
  · exact n7922_0_0j4
  · exact n7922_0_0j5
  · exact n7922_0_0j6
  · exact n7922_0_0j7
  · exact n7922_0_0j8
  · exact n7922_0_0j9
  · exact n7922_0_0j10
private theorem n7923_0_0j0 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t0
private theorem n7923_0_0j1 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t1
private theorem n7923_0_0j2 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t2
private theorem n7923_0_0j3 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t3
private theorem n7923_0_0j5 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t5
private theorem n7923_0_0j6 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7923_0_0v (fun _ => activeSpan132) n7923_0_0t6
private theorem n7923_0_0j7 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t7
private theorem n7923_0_0j8 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t8
private theorem n7923_0_0j9 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7923_0_0v (by simp) n7923_0_0t9
private theorem n7923_0_0j4 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7923_valid endpointValue7924_valid endpointPass7923_4
private theorem n7923_0_0j10 : SpanFeatureComponent (atomOwner ⟨7923,by decide⟩) 132 (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) (⟨58789819,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7923_valid endpointValue7924_valid endpointPass7923_10
theorem atomReplay7923 : Numerics.SpanFeatureBounds (atomOwner ⟨7923,by decide⟩) (atomSpan ⟨7923,by decide⟩) (atomLeft ⟨7923,by decide⟩) (atomRight ⟨7923,by decide⟩) := by
  have hs : atomSpan ⟨7923,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7923,by decide⟩ = (⟨752495569,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7923,by decide⟩ = (⟨58789819,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7923_0_0j0
  · exact n7923_0_0j1
  · exact n7923_0_0j2
  · exact n7923_0_0j3
  · exact n7923_0_0j4
  · exact n7923_0_0j5
  · exact n7923_0_0j6
  · exact n7923_0_0j7
  · exact n7923_0_0j8
  · exact n7923_0_0j9
  · exact n7923_0_0j10
private theorem n7924_0_0j0 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t0
private theorem n7924_0_0j1 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t1
private theorem n7924_0_0j2 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t2
private theorem n7924_0_0j3 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t3
private theorem n7924_0_0j5 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t5
private theorem n7924_0_0j6 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7924_0_0v (fun _ => activeSpan132) n7924_0_0t6
private theorem n7924_0_0j7 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t7
private theorem n7924_0_0j8 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t8
private theorem n7924_0_0j9 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7924_0_0v (by simp) n7924_0_0t9
private theorem n7924_0_0j4 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7924_valid endpointValue7925_valid endpointPass7924_4
private theorem n7924_0_0j10 : SpanFeatureComponent (atomOwner ⟨7924,by decide⟩) 132 (⟨58789819,88473600,by decide,by decide⟩ : ℚ) (⟨139356233,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7924_valid endpointValue7925_valid endpointPass7924_10
theorem atomReplay7924 : Numerics.SpanFeatureBounds (atomOwner ⟨7924,by decide⟩) (atomSpan ⟨7924,by decide⟩) (atomLeft ⟨7924,by decide⟩) (atomRight ⟨7924,by decide⟩) := by
  have hs : atomSpan ⟨7924,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7924,by decide⟩ = (⟨58789819,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7924,by decide⟩ = (⟨139356233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7924_0_0j0
  · exact n7924_0_0j1
  · exact n7924_0_0j2
  · exact n7924_0_0j3
  · exact n7924_0_0j4
  · exact n7924_0_0j5
  · exact n7924_0_0j6
  · exact n7924_0_0j7
  · exact n7924_0_0j8
  · exact n7924_0_0j9
  · exact n7924_0_0j10
private theorem n7925_0_0j0 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t0
private theorem n7925_0_0j1 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t1
private theorem n7925_0_0j2 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t2
private theorem n7925_0_0j3 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t3
private theorem n7925_0_0j5 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t5
private theorem n7925_0_0j6 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7925_0_0v (fun _ => activeSpan132) n7925_0_0t6
private theorem n7925_0_0j7 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t7
private theorem n7925_0_0j8 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t8
private theorem n7925_0_0j9 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7925_0_0v (by simp) n7925_0_0t9
private theorem n7925_0_0j4 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7925_valid endpointValue7926_valid endpointPass7925_4
private theorem n7925_0_0j10 : SpanFeatureComponent (atomOwner ⟨7925,by decide⟩) 132 (⟨139356233,209715200,by decide,by decide⟩ : ℚ) (⟨470335933,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7925_valid endpointValue7926_valid endpointPass7925_10
theorem atomReplay7925 : Numerics.SpanFeatureBounds (atomOwner ⟨7925,by decide⟩) (atomSpan ⟨7925,by decide⟩) (atomLeft ⟨7925,by decide⟩) (atomRight ⟨7925,by decide⟩) := by
  have hs : atomSpan ⟨7925,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7925,by decide⟩ = (⟨139356233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7925,by decide⟩ = (⟨470335933,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7925_0_0j0
  · exact n7925_0_0j1
  · exact n7925_0_0j2
  · exact n7925_0_0j3
  · exact n7925_0_0j4
  · exact n7925_0_0j5
  · exact n7925_0_0j6
  · exact n7925_0_0j7
  · exact n7925_0_0j8
  · exact n7925_0_0j9
  · exact n7925_0_0j10
private theorem n7926_0_0j0 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t0
private theorem n7926_0_0j1 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t1
private theorem n7926_0_0j2 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t2
private theorem n7926_0_0j3 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t3
private theorem n7926_0_0j5 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t5
private theorem n7926_0_0j6 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7926_0_0v (fun _ => activeSpan132) n7926_0_0t6
private theorem n7926_0_0j7 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t7
private theorem n7926_0_0j8 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t8
private theorem n7926_0_0j9 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7926_0_0v (by simp) n7926_0_0t9
private theorem n7926_0_0j4 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7926_valid endpointValue7927_valid endpointPass7926_4
private theorem n7926_0_0j10 : SpanFeatureComponent (atomOwner ⟨7926,by decide⟩) 132 (⟨470335933,707788800,by decide,by decide⟩ : ℚ) (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7926_valid endpointValue7927_valid endpointPass7926_10
theorem atomReplay7926 : Numerics.SpanFeatureBounds (atomOwner ⟨7926,by decide⟩) (atomSpan ⟨7926,by decide⟩) (atomLeft ⟨7926,by decide⟩) (atomRight ⟨7926,by decide⟩) := by
  have hs : atomSpan ⟨7926,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7926,by decide⟩ = (⟨470335933,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7926,by decide⟩ = (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7926_0_0j0
  · exact n7926_0_0j1
  · exact n7926_0_0j2
  · exact n7926_0_0j3
  · exact n7926_0_0j4
  · exact n7926_0_0j5
  · exact n7926_0_0j6
  · exact n7926_0_0j7
  · exact n7926_0_0j8
  · exact n7926_0_0j9
  · exact n7926_0_0j10
private theorem n7927_0_0j0 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t0
private theorem n7927_0_0j1 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t1
private theorem n7927_0_0j2 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t2
private theorem n7927_0_0j3 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t3
private theorem n7927_0_0j5 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t5
private theorem n7927_0_0j6 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7927_0_0v (fun _ => activeSpan132) n7927_0_0t6
private theorem n7927_0_0j7 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t7
private theorem n7927_0_0j8 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t8
private theorem n7927_0_0j9 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7927_0_0v (by simp) n7927_0_0t9
private theorem n7927_0_0j4 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7927_valid endpointValue7928_valid endpointPass7927_4
private theorem n7927_0_0j10 : SpanFeatureComponent (atomOwner ⟨7927,by decide⟩) 132 (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) (⟨54439,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7927_valid endpointValue7928_valid endpointPass7927_10
theorem atomReplay7927 : Numerics.SpanFeatureBounds (atomOwner ⟨7927,by decide⟩) (atomSpan ⟨7927,by decide⟩) (atomLeft ⟨7927,by decide⟩) (atomRight ⟨7927,by decide⟩) := by
  have hs : atomSpan ⟨7927,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7927,by decide⟩ = (⟨3762755929,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7927,by decide⟩ = (⟨54439,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7927_0_0j0
  · exact n7927_0_0j1
  · exact n7927_0_0j2
  · exact n7927_0_0j3
  · exact n7927_0_0j4
  · exact n7927_0_0j5
  · exact n7927_0_0j6
  · exact n7927_0_0j7
  · exact n7927_0_0j8
  · exact n7927_0_0j9
  · exact n7927_0_0j10
private theorem n7928_0_0j0 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t0
private theorem n7928_0_0j1 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t1
private theorem n7928_0_0j2 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t2
private theorem n7928_0_0j3 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t3
private theorem n7928_0_0j5 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t5
private theorem n7928_0_0j6 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7928_0_0v (fun _ => activeSpan132) n7928_0_0t6
private theorem n7928_0_0j7 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t7
private theorem n7928_0_0j8 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t8
private theorem n7928_0_0j9 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7928_0_0v (by simp) n7928_0_0t9
private theorem n7928_0_0j4 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7928_valid endpointValue7929_valid endpointPass7928_4
private theorem n7928_0_0j10 : SpanFeatureComponent (atomOwner ⟨7928,by decide⟩) 132 (⟨54439,81920,by decide,by decide⟩ : ℚ) (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7928_valid endpointValue7929_valid endpointPass7928_10
theorem atomReplay7928 : Numerics.SpanFeatureBounds (atomOwner ⟨7928,by decide⟩) (atomSpan ⟨7928,by decide⟩) (atomLeft ⟨7928,by decide⟩) (atomRight ⟨7928,by decide⟩) := by
  have hs : atomSpan ⟨7928,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7928,by decide⟩ = (⟨54439,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7928,by decide⟩ = (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7928_0_0j0
  · exact n7928_0_0j1
  · exact n7928_0_0j2
  · exact n7928_0_0j3
  · exact n7928_0_0j4
  · exact n7928_0_0j5
  · exact n7928_0_0j6
  · exact n7928_0_0j7
  · exact n7928_0_0j8
  · exact n7928_0_0j9
  · exact n7928_0_0j10
private theorem n7929_0_0j0 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t0
private theorem n7929_0_0j1 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t1
private theorem n7929_0_0j2 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t2
private theorem n7929_0_0j3 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t3
private theorem n7929_0_0j5 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t5
private theorem n7929_0_0j6 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7929_0_0v (fun _ => activeSpan132) n7929_0_0t6
private theorem n7929_0_0j7 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t7
private theorem n7929_0_0j8 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t8
private theorem n7929_0_0j9 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7929_0_0v (by simp) n7929_0_0t9
private theorem n7929_0_0j4 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7929_valid endpointValue7930_valid endpointPass7929_4
private theorem n7929_0_0j10 : SpanFeatureComponent (atomOwner ⟨7929,by decide⟩) 132 (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) (⟨470369627,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7929_valid endpointValue7930_valid endpointPass7929_10
theorem atomReplay7929 : Numerics.SpanFeatureBounds (atomOwner ⟨7929,by decide⟩) (atomSpan ⟨7929,by decide⟩) (atomLeft ⟨7929,by decide⟩) (atomRight ⟨7929,by decide⟩) := by
  have hs : atomSpan ⟨7929,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7929,by decide⟩ = (⟨3762890711,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7929,by decide⟩ = (⟨470369627,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7929_0_0j0
  · exact n7929_0_0j1
  · exact n7929_0_0j2
  · exact n7929_0_0j3
  · exact n7929_0_0j4
  · exact n7929_0_0j5
  · exact n7929_0_0j6
  · exact n7929_0_0j7
  · exact n7929_0_0j8
  · exact n7929_0_0j9
  · exact n7929_0_0j10
private theorem n7930_0_0j0 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t0
private theorem n7930_0_0j1 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t1
private theorem n7930_0_0j2 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t2
private theorem n7930_0_0j3 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t3
private theorem n7930_0_0j5 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t5
private theorem n7930_0_0j6 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7930_0_0v (fun _ => activeSpan132) n7930_0_0t6
private theorem n7930_0_0j7 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t7
private theorem n7930_0_0j8 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t8
private theorem n7930_0_0j9 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7930_0_0v (by simp) n7930_0_0t9
private theorem n7930_0_0j4 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7930_valid endpointValue7931_valid endpointPass7930_4
private theorem n7930_0_0j10 : SpanFeatureComponent (atomOwner ⟨7930,by decide⟩) 132 (⟨470369627,707788800,by decide,by decide⟩ : ℚ) (⟨139371207,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7930_valid endpointValue7931_valid endpointPass7930_10
theorem atomReplay7930 : Numerics.SpanFeatureBounds (atomOwner ⟨7930,by decide⟩) (atomSpan ⟨7930,by decide⟩) (atomLeft ⟨7930,by decide⟩) (atomRight ⟨7930,by decide⟩) := by
  have hs : atomSpan ⟨7930,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7930,by decide⟩ = (⟨470369627,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7930,by decide⟩ = (⟨139371207,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7930_0_0j0
  · exact n7930_0_0j1
  · exact n7930_0_0j2
  · exact n7930_0_0j3
  · exact n7930_0_0j4
  · exact n7930_0_0j5
  · exact n7930_0_0j6
  · exact n7930_0_0j7
  · exact n7930_0_0j8
  · exact n7930_0_0j9
  · exact n7930_0_0j10
private theorem n7931_0_0j0 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t0
private theorem n7931_0_0j1 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t1
private theorem n7931_0_0j2 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t2
private theorem n7931_0_0j3 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t3
private theorem n7931_0_0j5 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t5
private theorem n7931_0_0j6 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7931_0_0v (fun _ => activeSpan132) n7931_0_0t6
private theorem n7931_0_0j7 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t7
private theorem n7931_0_0j8 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t8
private theorem n7931_0_0j9 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7931_0_0v (by simp) n7931_0_0t9
private theorem n7931_0_0j4 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7931_valid endpointValue7932_valid endpointPass7931_4
private theorem n7931_0_0j10 : SpanFeatureComponent (atomOwner ⟨7931,by decide⟩) 132 (⟨139371207,209715200,by decide,by decide⟩ : ℚ) (⟨58798241,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7931_valid endpointValue7932_valid endpointPass7931_10
theorem atomReplay7931 : Numerics.SpanFeatureBounds (atomOwner ⟨7931,by decide⟩) (atomSpan ⟨7931,by decide⟩) (atomLeft ⟨7931,by decide⟩) (atomRight ⟨7931,by decide⟩) := by
  have hs : atomSpan ⟨7931,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7931,by decide⟩ = (⟨139371207,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7931,by decide⟩ = (⟨58798241,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7931_0_0j0
  · exact n7931_0_0j1
  · exact n7931_0_0j2
  · exact n7931_0_0j3
  · exact n7931_0_0j4
  · exact n7931_0_0j5
  · exact n7931_0_0j6
  · exact n7931_0_0j7
  · exact n7931_0_0j8
  · exact n7931_0_0j9
  · exact n7931_0_0j10
private theorem n7932_0_0j0 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t0
private theorem n7932_0_0j1 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t1
private theorem n7932_0_0j2 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t2
private theorem n7932_0_0j3 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t3
private theorem n7932_0_0j5 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t5
private theorem n7932_0_0j6 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7932_0_0v (fun _ => activeSpan132) n7932_0_0t6
private theorem n7932_0_0j7 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t7
private theorem n7932_0_0j8 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t8
private theorem n7932_0_0j9 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7932_0_0v (by simp) n7932_0_0t9
private theorem n7932_0_0j4 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7932_valid endpointValue7933_valid endpointPass7932_4
private theorem n7932_0_0j10 : SpanFeatureComponent (atomOwner ⟨7932,by decide⟩) 132 (⟨58798241,88473600,by decide,by decide⟩ : ℚ) (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7932_valid endpointValue7933_valid endpointPass7932_10
theorem atomReplay7932 : Numerics.SpanFeatureBounds (atomOwner ⟨7932,by decide⟩) (atomSpan ⟨7932,by decide⟩) (atomLeft ⟨7932,by decide⟩) (atomRight ⟨7932,by decide⟩) := by
  have hs : atomSpan ⟨7932,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7932,by decide⟩ = (⟨58798241,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7932,by decide⟩ = (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7932_0_0j0
  · exact n7932_0_0j1
  · exact n7932_0_0j2
  · exact n7932_0_0j3
  · exact n7932_0_0j4
  · exact n7932_0_0j5
  · exact n7932_0_0j6
  · exact n7932_0_0j7
  · exact n7932_0_0j8
  · exact n7932_0_0j9
  · exact n7932_0_0j10
private theorem n7933_0_0j0 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t0
private theorem n7933_0_0j1 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t1
private theorem n7933_0_0j2 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t2
private theorem n7933_0_0j3 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t3
private theorem n7933_0_0j5 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t5
private theorem n7933_0_0j6 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7933_0_0v (fun _ => activeSpan132) n7933_0_0t6
private theorem n7933_0_0j7 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t7
private theorem n7933_0_0j8 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t8
private theorem n7933_0_0j9 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7933_0_0v (by simp) n7933_0_0t9
private theorem n7933_0_0j4 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7933_valid endpointValue7934_valid endpointPass7933_4
private theorem n7933_0_0j10 : SpanFeatureComponent (atomOwner ⟨7933,by decide⟩) 132 (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) (⟨17422291,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7933_valid endpointValue7934_valid endpointPass7933_10
theorem atomReplay7933 : Numerics.SpanFeatureBounds (atomOwner ⟨7933,by decide⟩) (atomSpan ⟨7933,by decide⟩) (atomLeft ⟨7933,by decide⟩) (atomRight ⟨7933,by decide⟩) := by
  have hs : atomSpan ⟨7933,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7933,by decide⟩ = (⟨752630303,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7933,by decide⟩ = (⟨17422291,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7933_0_0j0
  · exact n7933_0_0j1
  · exact n7933_0_0j2
  · exact n7933_0_0j3
  · exact n7933_0_0j4
  · exact n7933_0_0j5
  · exact n7933_0_0j6
  · exact n7933_0_0j7
  · exact n7933_0_0j8
  · exact n7933_0_0j9
  · exact n7933_0_0j10
private theorem n7934_0_0j0 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t0
private theorem n7934_0_0j1 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t1
private theorem n7934_0_0j2 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t2
private theorem n7934_0_0j3 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t3
private theorem n7934_0_0j5 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t5
private theorem n7934_0_0j6 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7934_0_0v (fun _ => activeSpan132) n7934_0_0t6
private theorem n7934_0_0j7 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t7
private theorem n7934_0_0j8 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t8
private theorem n7934_0_0j9 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7934_0_0v (by simp) n7934_0_0t9
private theorem n7934_0_0j4 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7934_valid endpointValue7935_valid endpointPass7934_4
private theorem n7934_0_0j10 : SpanFeatureComponent (atomOwner ⟨7934,by decide⟩) 132 (⟨17422291,26214400,by decide,by decide⟩ : ℚ) (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7934_valid endpointValue7935_valid endpointPass7934_10
theorem atomReplay7934 : Numerics.SpanFeatureBounds (atomOwner ⟨7934,by decide⟩) (atomSpan ⟨7934,by decide⟩) (atomLeft ⟨7934,by decide⟩) (atomRight ⟨7934,by decide⟩) := by
  have hs : atomSpan ⟨7934,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7934,by decide⟩ = (⟨17422291,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7934,by decide⟩ = (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7934_0_0j0
  · exact n7934_0_0j1
  · exact n7934_0_0j2
  · exact n7934_0_0j3
  · exact n7934_0_0j4
  · exact n7934_0_0j5
  · exact n7934_0_0j6
  · exact n7934_0_0j7
  · exact n7934_0_0j8
  · exact n7934_0_0j9
  · exact n7934_0_0j10
private theorem n7935_0_0j0 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t0
private theorem n7935_0_0j1 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t1
private theorem n7935_0_0j2 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t2
private theorem n7935_0_0j3 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t3
private theorem n7935_0_0j5 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t5
private theorem n7935_0_0j6 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7935_0_0v (fun _ => activeSpan132) n7935_0_0t6
private theorem n7935_0_0j7 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t7
private theorem n7935_0_0j8 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t8
private theorem n7935_0_0j9 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7935_0_0v (by simp) n7935_0_0t9
private theorem n7935_0_0j4 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7935_valid endpointValue7936_valid endpointPass7935_4
private theorem n7935_0_0j10 : SpanFeatureComponent (atomOwner ⟨7935,by decide⟩) 132 (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7935_valid endpointValue7936_valid endpointPass7935_10
theorem atomReplay7935 : Numerics.SpanFeatureBounds (atomOwner ⟨7935,by decide⟩) (atomSpan ⟨7935,by decide⟩) (atomLeft ⟨7935,by decide⟩) (atomRight ⟨7935,by decide⟩) := by
  have hs : atomSpan ⟨7935,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7935,by decide⟩ = (⟨3763277441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7935,by decide⟩ = (⟨3589,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7935_0_0j0
  · exact n7935_0_0j1
  · exact n7935_0_0j2
  · exact n7935_0_0j3
  · exact n7935_0_0j4
  · exact n7935_0_0j5
  · exact n7935_0_0j6
  · exact n7935_0_0j7
  · exact n7935_0_0j8
  · exact n7935_0_0j9
  · exact n7935_0_0j10

theorem replayPart247 : CoversIndices AtomReplayed 7904 7936 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7904 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7904
  · intro h
    exact atomReplay7905
  · intro h
    exact atomReplay7906
  · intro h
    exact atomReplay7907
  · intro h
    exact atomReplay7908
  · intro h
    exact atomReplay7909
  · intro h
    exact atomReplay7910
  · intro h
    exact atomReplay7911
  · intro h
    exact atomReplay7912
  · intro h
    exact atomReplay7913
  · intro h
    exact atomReplay7914
  · intro h
    exact atomReplay7915
  · intro h
    exact atomReplay7916
  · intro h
    exact atomReplay7917
  · intro h
    exact atomReplay7918
  · intro h
    exact atomReplay7919
  · intro h
    exact atomReplay7920
  · intro h
    exact atomReplay7921
  · intro h
    exact atomReplay7922
  · intro h
    exact atomReplay7923
  · intro h
    exact atomReplay7924
  · intro h
    exact atomReplay7925
  · intro h
    exact atomReplay7926
  · intro h
    exact atomReplay7927
  · intro h
    exact atomReplay7928
  · intro h
    exact atomReplay7929
  · intro h
    exact atomReplay7930
  · intro h
    exact atomReplay7931
  · intro h
    exact atomReplay7932
  · intro h
    exact atomReplay7933
  · intro h
    exact atomReplay7934
  · intro h
    exact atomReplay7935
end Frankl.CertificateFeature
