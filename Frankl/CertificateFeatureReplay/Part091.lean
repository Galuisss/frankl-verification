import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part091
import Frankl.CertificateFeatureReplay.Part089
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2912_0_0j0 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t0
private theorem n2912_0_0j1 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t1
private theorem n2912_0_0j2 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t2
private theorem n2912_0_0j3 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t3
private theorem n2912_0_0j5 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t5
private theorem n2912_0_0j6 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2912_0_0v (fun _ => activeSpan124) n2912_0_0t6
private theorem n2912_0_0j7 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t7
private theorem n2912_0_0j8 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t8
private theorem n2912_0_0j9 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2912_0_0v (by simp) n2912_0_0t9
private theorem n2912_0_0j4 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2912_valid endpointValue2913_valid endpointPass2912_4
private theorem n2912_0_0j10 : SpanFeatureComponent (atomOwner ⟨2912,by decide⟩) 124 (⟨130982599,209715200,by decide,by decide⟩ : ℚ) (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2912_valid endpointValue2913_valid endpointPass2912_10
theorem atomReplay2912 : Numerics.SpanFeatureBounds (atomOwner ⟨2912,by decide⟩) (atomSpan ⟨2912,by decide⟩) (atomLeft ⟨2912,by decide⟩) (atomRight ⟨2912,by decide⟩) := by
  have hs : atomSpan ⟨2912,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2912,by decide⟩ = (⟨130982599,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2912,by decide⟩ = (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2912_0_0j0
  · exact n2912_0_0j1
  · exact n2912_0_0j2
  · exact n2912_0_0j3
  · exact n2912_0_0j4
  · exact n2912_0_0j5
  · exact n2912_0_0j6
  · exact n2912_0_0j7
  · exact n2912_0_0j8
  · exact n2912_0_0j9
  · exact n2912_0_0j10
private theorem n2913_0_0j0 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t0
private theorem n2913_0_0j1 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t1
private theorem n2913_0_0j2 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t2
private theorem n2913_0_0j3 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t3
private theorem n2913_0_0j5 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t5
private theorem n2913_0_0j6 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2913_0_0v (fun _ => activeSpan124) n2913_0_0t6
private theorem n2913_0_0j7 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t7
private theorem n2913_0_0j8 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t8
private theorem n2913_0_0j9 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2913_0_0v (by simp) n2913_0_0t9
private theorem n2913_0_0j4 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2913_valid endpointValue2914_valid endpointPass2913_4
private theorem n2913_0_0j10 : SpanFeatureComponent (atomOwner ⟨2913,by decide⟩) 124 (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) (⟨55259297,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2913_valid endpointValue2914_valid endpointPass2913_10
theorem atomReplay2913 : Numerics.SpanFeatureBounds (atomOwner ⟨2913,by decide⟩) (atomSpan ⟨2913,by decide⟩) (atomLeft ⟨2913,by decide⟩) (atomRight ⟨2913,by decide⟩) := by
  have hs : atomSpan ⟨2913,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2913,by decide⟩ = (⟨5658500293,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2913,by decide⟩ = (⟨55259297,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2913_0_0j0
  · exact n2913_0_0j1
  · exact n2913_0_0j2
  · exact n2913_0_0j3
  · exact n2913_0_0j4
  · exact n2913_0_0j5
  · exact n2913_0_0j6
  · exact n2913_0_0j7
  · exact n2913_0_0j8
  · exact n2913_0_0j9
  · exact n2913_0_0j10
private theorem n2914_0_0j0 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t0
private theorem n2914_0_0j1 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t1
private theorem n2914_0_0j2 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t2
private theorem n2914_0_0j3 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t3
private theorem n2914_0_0j5 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t5
private theorem n2914_0_0j6 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2914_0_0v (fun _ => activeSpan124) n2914_0_0t6
private theorem n2914_0_0j7 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t7
private theorem n2914_0_0j8 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t8
private theorem n2914_0_0j9 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2914_0_0v (by simp) n2914_0_0t9
private theorem n2914_0_0j4 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2914_valid endpointValue2915_valid endpointPass2914_4
private theorem n2914_0_0j10 : SpanFeatureComponent (atomOwner ⟨2914,by decide⟩) 124 (⟨55259297,88473600,by decide,by decide⟩ : ℚ) (⟨41915581,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2914_valid endpointValue2915_valid endpointPass2914_10
theorem atomReplay2914 : Numerics.SpanFeatureBounds (atomOwner ⟨2914,by decide⟩) (atomSpan ⟨2914,by decide⟩) (atomLeft ⟨2914,by decide⟩) (atomRight ⟨2914,by decide⟩) := by
  have hs : atomSpan ⟨2914,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2914,by decide⟩ = (⟨55259297,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2914,by decide⟩ = (⟨41915581,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2914_0_0j0
  · exact n2914_0_0j1
  · exact n2914_0_0j2
  · exact n2914_0_0j3
  · exact n2914_0_0j4
  · exact n2914_0_0j5
  · exact n2914_0_0j6
  · exact n2914_0_0j7
  · exact n2914_0_0j8
  · exact n2914_0_0j9
  · exact n2914_0_0j10
private theorem n2915_0_0j0 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t0
private theorem n2915_0_0j1 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t1
private theorem n2915_0_0j2 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t2
private theorem n2915_0_0j3 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t3
private theorem n2915_0_0j5 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t5
private theorem n2915_0_0j6 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2915_0_0v (fun _ => activeSpan124) n2915_0_0t6
private theorem n2915_0_0j7 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t7
private theorem n2915_0_0j8 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t8
private theorem n2915_0_0j9 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2915_0_0v (by simp) n2915_0_0t9
private theorem n2915_0_0j4 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2915_valid endpointValue2916_valid endpointPass2915_4
private theorem n2915_0_0j10 : SpanFeatureComponent (atomOwner ⟨2915,by decide⟩) 124 (⟨41915581,67108864,by decide,by decide⟩ : ℚ) (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2915_valid endpointValue2916_valid endpointPass2915_10
theorem atomReplay2915 : Numerics.SpanFeatureBounds (atomOwner ⟨2915,by decide⟩) (atomSpan ⟨2915,by decide⟩) (atomLeft ⟨2915,by decide⟩) (atomRight ⟨2915,by decide⟩) := by
  have hs : atomSpan ⟨2915,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2915,by decide⟩ = (⟨41915581,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2915,by decide⟩ = (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2915_0_0j0
  · exact n2915_0_0j1
  · exact n2915_0_0j2
  · exact n2915_0_0j3
  · exact n2915_0_0j4
  · exact n2915_0_0j5
  · exact n2915_0_0j6
  · exact n2915_0_0j7
  · exact n2915_0_0j8
  · exact n2915_0_0j9
  · exact n2915_0_0j10
private theorem n2916_0_0j0 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t0
private theorem n2916_0_0j1 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t1
private theorem n2916_0_0j2 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t2
private theorem n2916_0_0j3 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t3
private theorem n2916_0_0j5 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t5
private theorem n2916_0_0j6 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2916_0_0v (fun _ => activeSpan124) n2916_0_0t6
private theorem n2916_0_0j7 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t7
private theorem n2916_0_0j8 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t8
private theorem n2916_0_0j9 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2916_0_0v (by simp) n2916_0_0t9
private theorem n2916_0_0j4 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2916_valid endpointValue2917_valid endpointPass2916_4
private theorem n2916_0_0j10 : SpanFeatureComponent (atomOwner ⟨2916,by decide⟩) 124 (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2916_valid endpointValue2917_valid endpointPass2916_10
theorem atomReplay2916 : Numerics.SpanFeatureBounds (atomOwner ⟨2916,by decide⟩) (atomSpan ⟨2916,by decide⟩) (atomLeft ⟨2916,by decide⟩) (atomRight ⟨2916,by decide⟩) := by
  have hs : atomSpan ⟨2916,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2916,by decide⟩ = (⟨3536659099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2916,by decide⟩ = (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2916_0_0j0
  · exact n2916_0_0j1
  · exact n2916_0_0j2
  · exact n2916_0_0j3
  · exact n2916_0_0j4
  · exact n2916_0_0j5
  · exact n2916_0_0j6
  · exact n2916_0_0j7
  · exact n2916_0_0j8
  · exact n2916_0_0j9
  · exact n2916_0_0j10
private theorem n2917_0_0j0 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t0
private theorem n2917_0_0j1 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t1
private theorem n2917_0_0j2 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t2
private theorem n2917_0_0j3 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t3
private theorem n2917_0_0j5 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t5
private theorem n2917_0_0j6 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2917_0_0v (fun _ => activeSpan124) n2917_0_0t6
private theorem n2917_0_0j7 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t7
private theorem n2917_0_0j8 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t8
private theorem n2917_0_0j9 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2917_0_0v (by simp) n2917_0_0t9
private theorem n2917_0_0j4 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2917_valid endpointValue2918_valid endpointPass2917_4
private theorem n2917_0_0j10 : SpanFeatureComponent (atomOwner ⟨2917,by decide⟩) 124 (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) (⟨3274743,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2917_valid endpointValue2918_valid endpointPass2917_10
theorem atomReplay2917 : Numerics.SpanFeatureBounds (atomOwner ⟨2917,by decide⟩) (atomSpan ⟨2917,by decide⟩) (atomLeft ⟨2917,by decide⟩) (atomRight ⟨2917,by decide⟩) := by
  have hs : atomSpan ⟨2917,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2917,by decide⟩ = (⟨28293526909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2917,by decide⟩ = (⟨3274743,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2917_0_0j0
  · exact n2917_0_0j1
  · exact n2917_0_0j2
  · exact n2917_0_0j3
  · exact n2917_0_0j4
  · exact n2917_0_0j5
  · exact n2917_0_0j6
  · exact n2917_0_0j7
  · exact n2917_0_0j8
  · exact n2917_0_0j9
  · exact n2917_0_0j10
private theorem n2918_0_0j0 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t0
private theorem n2918_0_0j1 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t1
private theorem n2918_0_0j2 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t2
private theorem n2918_0_0j3 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t3
private theorem n2918_0_0j5 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t5
private theorem n2918_0_0j6 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2918_0_0v (fun _ => activeSpan124) n2918_0_0t6
private theorem n2918_0_0j7 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t7
private theorem n2918_0_0j8 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t8
private theorem n2918_0_0j9 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2918_0_0v (by simp) n2918_0_0t9
private theorem n2918_0_0j4 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2918_valid endpointValue2919_valid endpointPass2918_4
private theorem n2918_0_0j10 : SpanFeatureComponent (atomOwner ⟨2918,by decide⟩) 124 (⟨3274743,5242880,by decide,by decide⟩ : ℚ) (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2918_valid endpointValue2919_valid endpointPass2918_10
theorem atomReplay2918 : Numerics.SpanFeatureBounds (atomOwner ⟨2918,by decide⟩) (atomSpan ⟨2918,by decide⟩) (atomLeft ⟨2918,by decide⟩) (atomRight ⟨2918,by decide⟩) := by
  have hs : atomSpan ⟨2918,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2918,by decide⟩ = (⟨3274743,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2918,by decide⟩ = (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2918_0_0j0
  · exact n2918_0_0j1
  · exact n2918_0_0j2
  · exact n2918_0_0j3
  · exact n2918_0_0j4
  · exact n2918_0_0j5
  · exact n2918_0_0j6
  · exact n2918_0_0j7
  · exact n2918_0_0j8
  · exact n2918_0_0j9
  · exact n2918_0_0j10
private theorem n2919_0_0j0 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t0
private theorem n2919_0_0j1 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t1
private theorem n2919_0_0j2 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t2
private theorem n2919_0_0j3 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t3
private theorem n2919_0_0j5 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t5
private theorem n2919_0_0j6 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2919_0_0v (fun _ => activeSpan124) n2919_0_0t6
private theorem n2919_0_0j7 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t7
private theorem n2919_0_0j8 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t8
private theorem n2919_0_0j9 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2919_0_0v (by simp) n2919_0_0t9
private theorem n2919_0_0j4 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2919_valid endpointValue2920_valid endpointPass2919_4
private theorem n2919_0_0j10 : SpanFeatureComponent (atomOwner ⟨2919,by decide⟩) 124 (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) (⟨141471401,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2919_valid endpointValue2920_valid endpointPass2919_10
theorem atomReplay2919 : Numerics.SpanFeatureBounds (atomOwner ⟨2919,by decide⟩) (atomSpan ⟨2919,by decide⟩) (atomLeft ⟨2919,by decide⟩) (atomRight ⟨2919,by decide⟩) := by
  have hs : atomSpan ⟨2919,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2919,by decide⟩ = (⟨28294030619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2919,by decide⟩ = (⟨141471401,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2919_0_0j0
  · exact n2919_0_0j1
  · exact n2919_0_0j2
  · exact n2919_0_0j3
  · exact n2919_0_0j4
  · exact n2919_0_0j5
  · exact n2919_0_0j6
  · exact n2919_0_0j7
  · exact n2919_0_0j8
  · exact n2919_0_0j9
  · exact n2919_0_0j10
private theorem n2920_0_0j0 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t0
private theorem n2920_0_0j1 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t1
private theorem n2920_0_0j2 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t2
private theorem n2920_0_0j3 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t3
private theorem n2920_0_0j5 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t5
private theorem n2920_0_0j6 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2920_0_0v (fun _ => activeSpan124) n2920_0_0t6
private theorem n2920_0_0j7 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t7
private theorem n2920_0_0j8 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t8
private theorem n2920_0_0j9 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2920_0_0v (by simp) n2920_0_0t9
private theorem n2920_0_0j4 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2920_valid endpointValue2921_valid endpointPass2920_4
private theorem n2920_0_0j10 : SpanFeatureComponent (atomOwner ⟨2920,by decide⟩) 124 (⟨141471401,226492416,by decide,by decide⟩ : ℚ) (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2920_valid endpointValue2921_valid endpointPass2920_10
theorem atomReplay2920 : Numerics.SpanFeatureBounds (atomOwner ⟨2920,by decide⟩) (atomSpan ⟨2920,by decide⟩) (atomLeft ⟨2920,by decide⟩) (atomRight ⟨2920,by decide⟩) := by
  have hs : atomSpan ⟨2920,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2920,by decide⟩ = (⟨141471401,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2920,by decide⟩ = (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2920_0_0j0
  · exact n2920_0_0j1
  · exact n2920_0_0j2
  · exact n2920_0_0j3
  · exact n2920_0_0j4
  · exact n2920_0_0j5
  · exact n2920_0_0j6
  · exact n2920_0_0j7
  · exact n2920_0_0j8
  · exact n2920_0_0j9
  · exact n2920_0_0j10
private theorem n2921_0_0j0 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t0
private theorem n2921_0_0j1 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t1
private theorem n2921_0_0j2 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t2
private theorem n2921_0_0j3 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t3
private theorem n2921_0_0j5 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t5
private theorem n2921_0_0j6 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2921_0_0v (fun _ => activeSpan124) n2921_0_0t6
private theorem n2921_0_0j7 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t7
private theorem n2921_0_0j8 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t8
private theorem n2921_0_0j9 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2921_0_0v (by simp) n2921_0_0t9
private theorem n2921_0_0j4 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2921_valid endpointValue2922_valid endpointPass2921_4
private theorem n2921_0_0j10 : SpanFeatureComponent (atomOwner ⟨2921,by decide⟩) 124 (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) (⟨3373,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2921_valid endpointValue2922_valid endpointPass2921_10
theorem atomReplay2921 : Numerics.SpanFeatureBounds (atomOwner ⟨2921,by decide⟩) (atomSpan ⟨2921,by decide⟩) (atomLeft ⟨2921,by decide⟩) (atomRight ⟨2921,by decide⟩) := by
  have hs : atomSpan ⟨2921,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2921,by decide⟩ = (⟨1047945491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2921,by decide⟩ = (⟨3373,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2921_0_0j0
  · exact n2921_0_0j1
  · exact n2921_0_0j2
  · exact n2921_0_0j3
  · exact n2921_0_0j4
  · exact n2921_0_0j5
  · exact n2921_0_0j6
  · exact n2921_0_0j7
  · exact n2921_0_0j8
  · exact n2921_0_0j9
  · exact n2921_0_0j10
private theorem n2922_0_0j0 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t0
private theorem n2922_0_0j1 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t1
private theorem n2922_0_0j2 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t2
private theorem n2922_0_0j3 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t3
private theorem n2922_0_0j5 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t5
private theorem n2922_0_0j6 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2922_0_0v (fun _ => activeSpan124) n2922_0_0t6
private theorem n2922_0_0j7 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t7
private theorem n2922_0_0j8 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t8
private theorem n2922_0_0j9 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2922_0_0v (by simp) n2922_0_0t9
private theorem n2922_0_0j4 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2922_valid endpointValue2923_valid endpointPass2922_4
private theorem n2922_0_0j10 : SpanFeatureComponent (atomOwner ⟨2922,by decide⟩) 124 (⟨3373,5400,by decide,by decide⟩ : ℚ) (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2922_valid endpointValue2923_valid endpointPass2922_10
theorem atomReplay2922 : Numerics.SpanFeatureBounds (atomOwner ⟨2922,by decide⟩) (atomSpan ⟨2922,by decide⟩) (atomLeft ⟨2922,by decide⟩) (atomRight ⟨2922,by decide⟩) := by
  have hs : atomSpan ⟨2922,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2922,by decide⟩ = (⟨3373,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2922,by decide⟩ = (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2922_0_0j0
  · exact n2922_0_0j1
  · exact n2922_0_0j2
  · exact n2922_0_0j3
  · exact n2922_0_0j4
  · exact n2922_0_0j5
  · exact n2922_0_0j6
  · exact n2922_0_0j7
  · exact n2922_0_0j8
  · exact n2922_0_0j9
  · exact n2922_0_0j10
private theorem n2923_0_0j0 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t0
private theorem n2923_0_0j1 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t1
private theorem n2923_0_0j2 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t2
private theorem n2923_0_0j3 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t3
private theorem n2923_0_0j5 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t5
private theorem n2923_0_0j6 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2923_0_0v (fun _ => activeSpan124) n2923_0_0t6
private theorem n2923_0_0j7 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t7
private theorem n2923_0_0j8 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t8
private theorem n2923_0_0j9 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2923_0_0v (by simp) n2923_0_0t9
private theorem n2923_0_0j4 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2923_valid endpointValue2924_valid endpointPass2923_4
private theorem n2923_0_0j10 : SpanFeatureComponent (atomOwner ⟨2923,by decide⟩) 124 (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) (⟨130996589,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2923_valid endpointValue2924_valid endpointPass2923_10
theorem atomReplay2923 : Numerics.SpanFeatureBounds (atomOwner ⟨2923,by decide⟩) (atomSpan ⟨2923,by decide⟩) (atomLeft ⟨2923,by decide⟩) (atomRight ⟨2923,by decide⟩) := by
  have hs : atomSpan ⟨2923,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2923,by decide⟩ = (⟨1131800791,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2923,by decide⟩ = (⟨130996589,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2923_0_0j0
  · exact n2923_0_0j1
  · exact n2923_0_0j2
  · exact n2923_0_0j3
  · exact n2923_0_0j4
  · exact n2923_0_0j5
  · exact n2923_0_0j6
  · exact n2923_0_0j7
  · exact n2923_0_0j8
  · exact n2923_0_0j9
  · exact n2923_0_0j10
private theorem n2924_0_0j0 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t0
private theorem n2924_0_0j1 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t1
private theorem n2924_0_0j2 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t2
private theorem n2924_0_0j3 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t3
private theorem n2924_0_0j5 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t5
private theorem n2924_0_0j6 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2924_0_0v (fun _ => activeSpan124) n2924_0_0t6
private theorem n2924_0_0j7 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t7
private theorem n2924_0_0j8 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t8
private theorem n2924_0_0j9 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2924_0_0v (by simp) n2924_0_0t9
private theorem n2924_0_0j4 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2924_valid endpointValue2925_valid endpointPass2924_4
private theorem n2924_0_0j10 : SpanFeatureComponent (atomOwner ⟨2924,by decide⟩) 124 (⟨130996589,209715200,by decide,by decide⟩ : ℚ) (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2924_valid endpointValue2925_valid endpointPass2924_10
theorem atomReplay2924 : Numerics.SpanFeatureBounds (atomOwner ⟨2924,by decide⟩) (atomSpan ⟨2924,by decide⟩) (atomLeft ⟨2924,by decide⟩) (atomRight ⟨2924,by decide⟩) := by
  have hs : atomSpan ⟨2924,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2924,by decide⟩ = (⟨130996589,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2924,by decide⟩ = (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2924_0_0j0
  · exact n2924_0_0j1
  · exact n2924_0_0j2
  · exact n2924_0_0j3
  · exact n2924_0_0j4
  · exact n2924_0_0j5
  · exact n2924_0_0j6
  · exact n2924_0_0j7
  · exact n2924_0_0j8
  · exact n2924_0_0j9
  · exact n2924_0_0j10
private theorem n2925_0_0j0 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t0
private theorem n2925_0_0j1 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t1
private theorem n2925_0_0j2 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t2
private theorem n2925_0_0j3 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t3
private theorem n2925_0_0j5 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t5
private theorem n2925_0_0j6 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2925_0_0v (fun _ => activeSpan124) n2925_0_0t6
private theorem n2925_0_0j7 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t7
private theorem n2925_0_0j8 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t8
private theorem n2925_0_0j9 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2925_0_0v (by simp) n2925_0_0t9
private theorem n2925_0_0j4 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2925_valid endpointValue2926_valid endpointPass2925_4
private theorem n2925_0_0j10 : SpanFeatureComponent (atomOwner ⟨2925,by decide⟩) 124 (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) (⟨442121023,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2925_valid endpointValue2926_valid endpointPass2925_10
theorem atomReplay2925 : Numerics.SpanFeatureBounds (atomOwner ⟨2925,by decide⟩) (atomSpan ⟨2925,by decide⟩) (atomLeft ⟨2925,by decide⟩) (atomRight ⟨2925,by decide⟩) := by
  have hs : atomSpan ⟨2925,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2925,by decide⟩ = (⟨1131820205,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2925,by decide⟩ = (⟨442121023,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2925_0_0j0
  · exact n2925_0_0j1
  · exact n2925_0_0j2
  · exact n2925_0_0j3
  · exact n2925_0_0j4
  · exact n2925_0_0j5
  · exact n2925_0_0j6
  · exact n2925_0_0j7
  · exact n2925_0_0j8
  · exact n2925_0_0j9
  · exact n2925_0_0j10
private theorem n2926_0_0j0 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t0
private theorem n2926_0_0j1 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t1
private theorem n2926_0_0j2 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t2
private theorem n2926_0_0j3 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t3
private theorem n2926_0_0j5 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t5
private theorem n2926_0_0j6 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2926_0_0v (fun _ => activeSpan124) n2926_0_0t6
private theorem n2926_0_0j7 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t7
private theorem n2926_0_0j8 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t8
private theorem n2926_0_0j9 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2926_0_0v (by simp) n2926_0_0t9
private theorem n2926_0_0j4 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2926_valid endpointValue2927_valid endpointPass2926_4
private theorem n2926_0_0j10 : SpanFeatureComponent (atomOwner ⟨2926,by decide⟩) 124 (⟨442121023,707788800,by decide,by decide⟩ : ℚ) (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2926_valid endpointValue2927_valid endpointPass2926_10
theorem atomReplay2926 : Numerics.SpanFeatureBounds (atomOwner ⟨2926,by decide⟩) (atomSpan ⟨2926,by decide⟩) (atomLeft ⟨2926,by decide⟩) (atomRight ⟨2926,by decide⟩) := by
  have hs : atomSpan ⟨2926,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2926,by decide⟩ = (⟨442121023,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2926,by decide⟩ = (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2926_0_0j0
  · exact n2926_0_0j1
  · exact n2926_0_0j2
  · exact n2926_0_0j3
  · exact n2926_0_0j4
  · exact n2926_0_0j5
  · exact n2926_0_0j6
  · exact n2926_0_0j7
  · exact n2926_0_0j8
  · exact n2926_0_0j9
  · exact n2926_0_0j10
private theorem n2927_0_0j0 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t0
private theorem n2927_0_0j1 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t1
private theorem n2927_0_0j2 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t2
private theorem n2927_0_0j3 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t3
private theorem n2927_0_0j5 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t5
private theorem n2927_0_0j6 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2927_0_0v (fun _ => activeSpan124) n2927_0_0t6
private theorem n2927_0_0j7 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t7
private theorem n2927_0_0j8 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t8
private theorem n2927_0_0j9 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2927_0_0v (by simp) n2927_0_0t9
private theorem n2927_0_0j4 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2927_valid endpointValue2928_valid endpointPass2927_4
private theorem n2927_0_0j10 : SpanFeatureComponent (atomOwner ⟨2927,by decide⟩) 124 (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2927_valid endpointValue2928_valid endpointPass2927_10
theorem atomReplay2927 : Numerics.SpanFeatureBounds (atomOwner ⟨2927,by decide⟩) (atomSpan ⟨2927,by decide⟩) (atomLeft ⟨2927,by decide⟩) (atomRight ⟨2927,by decide⟩) := by
  have hs : atomSpan ⟨2927,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2927,by decide⟩ = (⟨1047999417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2927,by decide⟩ = (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2927_0_0j0
  · exact n2927_0_0j1
  · exact n2927_0_0j2
  · exact n2927_0_0j3
  · exact n2927_0_0j4
  · exact n2927_0_0j5
  · exact n2927_0_0j6
  · exact n2927_0_0j7
  · exact n2927_0_0j8
  · exact n2927_0_0j9
  · exact n2927_0_0j10
private theorem n2928_0_0j0 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t0
private theorem n2928_0_0j1 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t1
private theorem n2928_0_0j2 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t2
private theorem n2928_0_0j3 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t3
private theorem n2928_0_0j5 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t5
private theorem n2928_0_0j6 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2928_0_0v (fun _ => activeSpan124) n2928_0_0t6
private theorem n2928_0_0j7 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t7
private theorem n2928_0_0j8 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t8
private theorem n2928_0_0j9 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2928_0_0v (by simp) n2928_0_0t9
private theorem n2928_0_0j4 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2928_valid endpointValue2929_valid endpointPass2928_4
private theorem n2928_0_0j10 : SpanFeatureComponent (atomOwner ⟨2928,by decide⟩) 124 (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2928_valid endpointValue2929_valid endpointPass2928_10
theorem atomReplay2928 : Numerics.SpanFeatureBounds (atomOwner ⟨2928,by decide⟩) (atomSpan ⟨2928,by decide⟩) (atomLeft ⟨2928,by decide⟩) (atomRight ⟨2928,by decide⟩) := by
  have hs : atomSpan ⟨2928,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2928,by decide⟩ = (⟨707405537,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2928,by decide⟩ = (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2928_0_0j0
  · exact n2928_0_0j1
  · exact n2928_0_0j2
  · exact n2928_0_0j3
  · exact n2928_0_0j4
  · exact n2928_0_0j5
  · exact n2928_0_0j6
  · exact n2928_0_0j7
  · exact n2928_0_0j8
  · exact n2928_0_0j9
  · exact n2928_0_0j10
private theorem n2929_0_0j0 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t0
private theorem n2929_0_0j1 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t1
private theorem n2929_0_0j2 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t2
private theorem n2929_0_0j3 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t3
private theorem n2929_0_0j5 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t5
private theorem n2929_0_0j6 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2929_0_0v (fun _ => activeSpan124) n2929_0_0t6
private theorem n2929_0_0j7 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t7
private theorem n2929_0_0j8 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t8
private theorem n2929_0_0j9 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2929_0_0v (by simp) n2929_0_0t9
private theorem n2929_0_0j4 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2929_valid endpointValue2930_valid endpointPass2929_4
private theorem n2929_0_0j10 : SpanFeatureComponent (atomOwner ⟨2929,by decide⟩) 124 (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) (⟨81877,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2929_valid endpointValue2930_valid endpointPass2929_10
theorem atomReplay2929 : Numerics.SpanFeatureBounds (atomOwner ⟨2929,by decide⟩) (atomSpan ⟨2929,by decide⟩) (atomLeft ⟨2929,by decide⟩) (atomRight ⟨2929,by decide⟩) := by
  have hs : atomSpan ⟨2929,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2929,by decide⟩ = (⟨28296457129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2929,by decide⟩ = (⟨81877,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2929_0_0j0
  · exact n2929_0_0j1
  · exact n2929_0_0j2
  · exact n2929_0_0j3
  · exact n2929_0_0j4
  · exact n2929_0_0j5
  · exact n2929_0_0j6
  · exact n2929_0_0j7
  · exact n2929_0_0j8
  · exact n2929_0_0j9
  · exact n2929_0_0j10
private theorem n2930_0_0j0 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t0
private theorem n2930_0_0j1 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t1
private theorem n2930_0_0j2 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t2
private theorem n2930_0_0j3 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t3
private theorem n2930_0_0j5 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t5
private theorem n2930_0_0j6 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2930_0_0v (fun _ => activeSpan124) n2930_0_0t6
private theorem n2930_0_0j7 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t7
private theorem n2930_0_0j8 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t8
private theorem n2930_0_0j9 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2930_0_0v (by simp) n2930_0_0t9
private theorem n2930_0_0j4 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2930_valid endpointValue2931_valid endpointPass2930_4
private theorem n2930_0_0j10 : SpanFeatureComponent (atomOwner ⟨2930,by decide⟩) 124 (⟨81877,131072,by decide,by decide⟩ : ℚ) (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2930_valid endpointValue2931_valid endpointPass2930_10
theorem atomReplay2930 : Numerics.SpanFeatureBounds (atomOwner ⟨2930,by decide⟩) (atomSpan ⟨2930,by decide⟩) (atomLeft ⟨2930,by decide⟩) (atomRight ⟨2930,by decide⟩) := by
  have hs : atomSpan ⟨2930,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2930,by decide⟩ = (⟨81877,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2930,by decide⟩ = (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2930_0_0j0
  · exact n2930_0_0j1
  · exact n2930_0_0j2
  · exact n2930_0_0j3
  · exact n2930_0_0j4
  · exact n2930_0_0j5
  · exact n2930_0_0j6
  · exact n2930_0_0j7
  · exact n2930_0_0j8
  · exact n2930_0_0j9
  · exact n2930_0_0j10
private theorem n2931_0_0j0 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t0
private theorem n2931_0_0j1 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t1
private theorem n2931_0_0j2 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t2
private theorem n2931_0_0j3 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t3
private theorem n2931_0_0j5 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t5
private theorem n2931_0_0j6 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2931_0_0v (fun _ => activeSpan124) n2931_0_0t6
private theorem n2931_0_0j7 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t7
private theorem n2931_0_0j8 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t8
private theorem n2931_0_0j9 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2931_0_0v (by simp) n2931_0_0t9
private theorem n2931_0_0j4 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2931_valid endpointValue2932_valid endpointPass2931_4
private theorem n2931_0_0j10 : SpanFeatureComponent (atomOwner ⟨2931,by decide⟩) 124 (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2931_valid endpointValue2932_valid endpointPass2931_10
theorem atomReplay2931 : Numerics.SpanFeatureBounds (atomOwner ⟨2931,by decide⟩) (atomSpan ⟨2931,by decide⟩) (atomLeft ⟨2931,by decide⟩) (atomRight ⟨2931,by decide⟩) := by
  have hs : atomSpan ⟨2931,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2931,by decide⟩ = (⟨28296923687,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2931,by decide⟩ = (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2931_0_0j0
  · exact n2931_0_0j1
  · exact n2931_0_0j2
  · exact n2931_0_0j3
  · exact n2931_0_0j4
  · exact n2931_0_0j5
  · exact n2931_0_0j6
  · exact n2931_0_0j7
  · exact n2931_0_0j8
  · exact n2931_0_0j9
  · exact n2931_0_0j10
private theorem n2932_0_0j0 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t0
private theorem n2932_0_0j1 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t1
private theorem n2932_0_0j2 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t2
private theorem n2932_0_0j3 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t3
private theorem n2932_0_0j5 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t5
private theorem n2932_0_0j6 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2932_0_0v (fun _ => activeSpan124) n2932_0_0t6
private theorem n2932_0_0j7 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t7
private theorem n2932_0_0j8 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t8
private theorem n2932_0_0j9 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2932_0_0v (by simp) n2932_0_0t9
private theorem n2932_0_0j4 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2932_valid endpointValue2933_valid endpointPass2932_4
private theorem n2932_0_0j10 : SpanFeatureComponent (atomOwner ⟨2932,by decide⟩) 124 (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) (⟨209610251,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2932_valid endpointValue2933_valid endpointPass2932_10
theorem atomReplay2932 : Numerics.SpanFeatureBounds (atomOwner ⟨2932,by decide⟩) (atomSpan ⟨2932,by decide⟩) (atomLeft ⟨2932,by decide⟩) (atomRight ⟨2932,by decide⟩) := by
  have hs : atomSpan ⟨2932,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2932,by decide⟩ = (⟨3537144323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2932,by decide⟩ = (⟨209610251,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2932_0_0j0
  · exact n2932_0_0j1
  · exact n2932_0_0j2
  · exact n2932_0_0j3
  · exact n2932_0_0j4
  · exact n2932_0_0j5
  · exact n2932_0_0j6
  · exact n2932_0_0j7
  · exact n2932_0_0j8
  · exact n2932_0_0j9
  · exact n2932_0_0j10
private theorem n2933_0_0j0 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t0
private theorem n2933_0_0j1 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t1
private theorem n2933_0_0j2 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t2
private theorem n2933_0_0j3 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t3
private theorem n2933_0_0j5 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t5
private theorem n2933_0_0j6 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2933_0_0v (fun _ => activeSpan124) n2933_0_0t6
private theorem n2933_0_0j7 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t7
private theorem n2933_0_0j8 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t8
private theorem n2933_0_0j9 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2933_0_0v (by simp) n2933_0_0t9
private theorem n2933_0_0j4 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2933_valid endpointValue2934_valid endpointPass2933_4
private theorem n2933_0_0j10 : SpanFeatureComponent (atomOwner ⟨2933,by decide⟩) 124 (⟨209610251,335544320,by decide,by decide⟩ : ℚ) (⟨442150181,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2933_valid endpointValue2934_valid endpointPass2933_10
theorem atomReplay2933 : Numerics.SpanFeatureBounds (atomOwner ⟨2933,by decide⟩) (atomSpan ⟨2933,by decide⟩) (atomLeft ⟨2933,by decide⟩) (atomRight ⟨2933,by decide⟩) := by
  have hs : atomSpan ⟨2933,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2933,by decide⟩ = (⟨209610251,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2933,by decide⟩ = (⟨442150181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2933_0_0j0
  · exact n2933_0_0j1
  · exact n2933_0_0j2
  · exact n2933_0_0j3
  · exact n2933_0_0j4
  · exact n2933_0_0j5
  · exact n2933_0_0j6
  · exact n2933_0_0j7
  · exact n2933_0_0j8
  · exact n2933_0_0j9
  · exact n2933_0_0j10
private theorem n2934_0_0j0 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t0
private theorem n2934_0_0j1 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t1
private theorem n2934_0_0j2 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t2
private theorem n2934_0_0j3 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t3
private theorem n2934_0_0j5 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t5
private theorem n2934_0_0j6 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2934_0_0v (fun _ => activeSpan124) n2934_0_0t6
private theorem n2934_0_0j7 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t7
private theorem n2934_0_0j8 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t8
private theorem n2934_0_0j9 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2934_0_0v (by simp) n2934_0_0t9
private theorem n2934_0_0j4 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2934_valid endpointValue2935_valid endpointPass2934_4
private theorem n2934_0_0j10 : SpanFeatureComponent (atomOwner ⟨2934,by decide⟩) 124 (⟨442150181,707788800,by decide,by decide⟩ : ℚ) (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2934_valid endpointValue2935_valid endpointPass2934_10
theorem atomReplay2934 : Numerics.SpanFeatureBounds (atomOwner ⟨2934,by decide⟩) (atomSpan ⟨2934,by decide⟩) (atomLeft ⟨2934,by decide⟩) (atomRight ⟨2934,by decide⟩) := by
  have hs : atomSpan ⟨2934,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2934,by decide⟩ = (⟨442150181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2934,by decide⟩ = (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2934_0_0j0
  · exact n2934_0_0j1
  · exact n2934_0_0j2
  · exact n2934_0_0j3
  · exact n2934_0_0j4
  · exact n2934_0_0j5
  · exact n2934_0_0j6
  · exact n2934_0_0j7
  · exact n2934_0_0j8
  · exact n2934_0_0j9
  · exact n2934_0_0j10
private theorem n2935_0_0j0 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t0
private theorem n2935_0_0j1 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t1
private theorem n2935_0_0j2 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t2
private theorem n2935_0_0j3 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t3
private theorem n2935_0_0j5 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t5
private theorem n2935_0_0j6 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2935_0_0v (fun _ => activeSpan124) n2935_0_0t6
private theorem n2935_0_0j7 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t7
private theorem n2935_0_0j8 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t8
private theorem n2935_0_0j9 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2935_0_0v (by simp) n2935_0_0t9
private theorem n2935_0_0j4 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2935_valid endpointValue2936_valid endpointPass2935_4
private theorem n2935_0_0j10 : SpanFeatureComponent (atomOwner ⟨2935,by decide⟩) 124 (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) (⟨131009547,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2935_valid endpointValue2936_valid endpointPass2935_10
theorem atomReplay2935 : Numerics.SpanFeatureBounds (atomOwner ⟨2935,by decide⟩) (atomSpan ⟨2935,by decide⟩) (atomLeft ⟨2935,by decide⟩) (atomRight ⟨2935,by decide⟩) := by
  have hs : atomSpan ⟨2935,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2935,by decide⟩ = (⟨1131913507,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2935,by decide⟩ = (⟨131009547,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2935_0_0j0
  · exact n2935_0_0j1
  · exact n2935_0_0j2
  · exact n2935_0_0j3
  · exact n2935_0_0j4
  · exact n2935_0_0j5
  · exact n2935_0_0j6
  · exact n2935_0_0j7
  · exact n2935_0_0j8
  · exact n2935_0_0j9
  · exact n2935_0_0j10
private theorem n2936_0_0j0 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t0
private theorem n2936_0_0j1 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t1
private theorem n2936_0_0j2 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t2
private theorem n2936_0_0j3 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t3
private theorem n2936_0_0j5 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t5
private theorem n2936_0_0j6 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2936_0_0v (fun _ => activeSpan124) n2936_0_0t6
private theorem n2936_0_0j7 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t7
private theorem n2936_0_0j8 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t8
private theorem n2936_0_0j9 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2936_0_0v (by simp) n2936_0_0t9
private theorem n2936_0_0j4 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2936_valid endpointValue2937_valid endpointPass2936_4
private theorem n2936_0_0j10 : SpanFeatureComponent (atomOwner ⟨2936,by decide⟩) 124 (⟨131009547,209715200,by decide,by decide⟩ : ℚ) (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2936_valid endpointValue2937_valid endpointPass2936_10
theorem atomReplay2936 : Numerics.SpanFeatureBounds (atomOwner ⟨2936,by decide⟩) (atomSpan ⟨2936,by decide⟩) (atomLeft ⟨2936,by decide⟩) (atomRight ⟨2936,by decide⟩) := by
  have hs : atomSpan ⟨2936,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2936,by decide⟩ = (⟨131009547,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2936,by decide⟩ = (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2936_0_0j0
  · exact n2936_0_0j1
  · exact n2936_0_0j2
  · exact n2936_0_0j3
  · exact n2936_0_0j4
  · exact n2936_0_0j5
  · exact n2936_0_0j6
  · exact n2936_0_0j7
  · exact n2936_0_0j8
  · exact n2936_0_0j9
  · exact n2936_0_0j10
private theorem n2937_0_0j0 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t0
private theorem n2937_0_0j1 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t1
private theorem n2937_0_0j2 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t2
private theorem n2937_0_0j3 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t3
private theorem n2937_0_0j5 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t5
private theorem n2937_0_0j6 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2937_0_0v (fun _ => activeSpan124) n2937_0_0t6
private theorem n2937_0_0j7 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t7
private theorem n2937_0_0j8 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t8
private theorem n2937_0_0j9 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2937_0_0v (by simp) n2937_0_0t9
private theorem n2937_0_0j4 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2937_valid endpointValue2938_valid endpointPass2937_4
private theorem n2937_0_0j10 : SpanFeatureComponent (atomOwner ⟨2937,by decide⟩) 124 (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) (⟨1381763,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2937_valid endpointValue2938_valid endpointPass2937_10
theorem atomReplay2937 : Numerics.SpanFeatureBounds (atomOwner ⟨2937,by decide⟩) (atomSpan ⟨2937,by decide⟩) (atomLeft ⟨2937,by decide⟩) (atomRight ⟨2937,by decide⟩) := by
  have hs : atomSpan ⟨2937,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2937,by decide⟩ = (⟨28298285009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2937,by decide⟩ = (⟨1381763,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2937_0_0j0
  · exact n2937_0_0j1
  · exact n2937_0_0j2
  · exact n2937_0_0j3
  · exact n2937_0_0j4
  · exact n2937_0_0j5
  · exact n2937_0_0j6
  · exact n2937_0_0j7
  · exact n2937_0_0j8
  · exact n2937_0_0j9
  · exact n2937_0_0j10
private theorem n2938_0_0j0 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t0
private theorem n2938_0_0j1 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t1
private theorem n2938_0_0j2 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t2
private theorem n2938_0_0j3 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t3
private theorem n2938_0_0j5 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t5
private theorem n2938_0_0j6 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2938_0_0v (fun _ => activeSpan124) n2938_0_0t6
private theorem n2938_0_0j7 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t7
private theorem n2938_0_0j8 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t8
private theorem n2938_0_0j9 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2938_0_0v (by simp) n2938_0_0t9
private theorem n2938_0_0j4 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2938_valid endpointValue2939_valid endpointPass2938_4
private theorem n2938_0_0j10 : SpanFeatureComponent (atomOwner ⟨2938,by decide⟩) 124 (⟨1381763,2211840,by decide,by decide⟩ : ℚ) (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2938_valid endpointValue2939_valid endpointPass2938_10
theorem atomReplay2938 : Numerics.SpanFeatureBounds (atomOwner ⟨2938,by decide⟩) (atomSpan ⟨2938,by decide⟩) (atomLeft ⟨2938,by decide⟩) (atomRight ⟨2938,by decide⟩) := by
  have hs : atomSpan ⟨2938,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2938,by decide⟩ = (⟨1381763,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2938,by decide⟩ = (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2938_0_0j0
  · exact n2938_0_0j1
  · exact n2938_0_0j2
  · exact n2938_0_0j3
  · exact n2938_0_0j4
  · exact n2938_0_0j5
  · exact n2938_0_0j6
  · exact n2938_0_0j7
  · exact n2938_0_0j8
  · exact n2938_0_0j9
  · exact n2938_0_0j10
private theorem n2939_0_0j0 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t0
private theorem n2939_0_0j1 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t1
private theorem n2939_0_0j2 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t2
private theorem n2939_0_0j3 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t3
private theorem n2939_0_0j5 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t5
private theorem n2939_0_0j6 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2939_0_0v (fun _ => activeSpan124) n2939_0_0t6
private theorem n2939_0_0j7 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t7
private theorem n2939_0_0j8 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t8
private theorem n2939_0_0j9 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2939_0_0v (by simp) n2939_0_0t9
private theorem n2939_0_0j4 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2939_valid endpointValue2940_valid endpointPass2939_4
private theorem n2939_0_0j10 : SpanFeatureComponent (atomOwner ⟨2939,by decide⟩) 124 (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) (⟨141494719,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2939_valid endpointValue2940_valid endpointPass2939_10
theorem atomReplay2939 : Numerics.SpanFeatureBounds (atomOwner ⟨2939,by decide⟩) (atomSpan ⟨2939,by decide⟩) (atomLeft ⟨2939,by decide⟩) (atomRight ⟨2939,by decide⟩) := by
  have hs : atomSpan ⟨2939,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2939,by decide⟩ = (⟨1048100957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2939,by decide⟩ = (⟨141494719,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2939_0_0j0
  · exact n2939_0_0j1
  · exact n2939_0_0j2
  · exact n2939_0_0j3
  · exact n2939_0_0j4
  · exact n2939_0_0j5
  · exact n2939_0_0j6
  · exact n2939_0_0j7
  · exact n2939_0_0j8
  · exact n2939_0_0j9
  · exact n2939_0_0j10
private theorem n2940_0_0j0 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t0
private theorem n2940_0_0j1 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t1
private theorem n2940_0_0j2 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t2
private theorem n2940_0_0j3 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t3
private theorem n2940_0_0j5 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t5
private theorem n2940_0_0j6 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2940_0_0v (fun _ => activeSpan124) n2940_0_0t6
private theorem n2940_0_0j7 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t7
private theorem n2940_0_0j8 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t8
private theorem n2940_0_0j9 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2940_0_0v (by simp) n2940_0_0t9
private theorem n2940_0_0j4 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2940_valid endpointValue2941_valid endpointPass2940_4
private theorem n2940_0_0j10 : SpanFeatureComponent (atomOwner ⟨2940,by decide⟩) 124 (⟨141494719,226492416,by decide,by decide⟩ : ℚ) (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2940_valid endpointValue2941_valid endpointPass2940_10
theorem atomReplay2940 : Numerics.SpanFeatureBounds (atomOwner ⟨2940,by decide⟩) (atomSpan ⟨2940,by decide⟩) (atomLeft ⟨2940,by decide⟩) (atomRight ⟨2940,by decide⟩) := by
  have hs : atomSpan ⟨2940,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2940,by decide⟩ = (⟨141494719,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2940,by decide⟩ = (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2940_0_0j0
  · exact n2940_0_0j1
  · exact n2940_0_0j2
  · exact n2940_0_0j3
  · exact n2940_0_0j4
  · exact n2940_0_0j5
  · exact n2940_0_0j6
  · exact n2940_0_0j7
  · exact n2940_0_0j8
  · exact n2940_0_0j9
  · exact n2940_0_0j10
private theorem n2941_0_0j0 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t0
private theorem n2941_0_0j1 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t1
private theorem n2941_0_0j2 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t2
private theorem n2941_0_0j3 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t3
private theorem n2941_0_0j5 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t5
private theorem n2941_0_0j6 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2941_0_0v (fun _ => activeSpan124) n2941_0_0t6
private theorem n2941_0_0j7 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t7
private theorem n2941_0_0j8 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t8
private theorem n2941_0_0j9 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2941_0_0v (by simp) n2941_0_0t9
private theorem n2941_0_0j4 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2941_valid endpointValue2942_valid endpointPass2941_4
private theorem n2941_0_0j10 : SpanFeatureComponent (atomOwner ⟨2941,by decide⟩) 124 (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) (⟨16376953,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2941_valid endpointValue2942_valid endpointPass2941_10
theorem atomReplay2941 : Numerics.SpanFeatureBounds (atomOwner ⟨2941,by decide⟩) (atomSpan ⟨2941,by decide⟩) (atomLeft ⟨2941,by decide⟩) (atomRight ⟨2941,by decide⟩) := by
  have hs : atomSpan ⟨2941,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2941,by decide⟩ = (⟨28299160117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2941,by decide⟩ = (⟨16376953,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2941_0_0j0
  · exact n2941_0_0j1
  · exact n2941_0_0j2
  · exact n2941_0_0j3
  · exact n2941_0_0j4
  · exact n2941_0_0j5
  · exact n2941_0_0j6
  · exact n2941_0_0j7
  · exact n2941_0_0j8
  · exact n2941_0_0j9
  · exact n2941_0_0j10
private theorem n2942_0_0j0 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t0
private theorem n2942_0_0j1 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t1
private theorem n2942_0_0j2 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t2
private theorem n2942_0_0j3 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t3
private theorem n2942_0_0j5 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t5
private theorem n2942_0_0j6 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2942_0_0v (fun _ => activeSpan124) n2942_0_0t6
private theorem n2942_0_0j7 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t7
private theorem n2942_0_0j8 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t8
private theorem n2942_0_0j9 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2942_0_0v (by simp) n2942_0_0t9
private theorem n2942_0_0j4 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2942_valid endpointValue2943_valid endpointPass2942_4
private theorem n2942_0_0j10 : SpanFeatureComponent (atomOwner ⟨2942,by decide⟩) 124 (⟨16376953,26214400,by decide,by decide⟩ : ℚ) (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2942_valid endpointValue2943_valid endpointPass2942_10
theorem atomReplay2942 : Numerics.SpanFeatureBounds (atomOwner ⟨2942,by decide⟩) (atomSpan ⟨2942,by decide⟩) (atomLeft ⟨2942,by decide⟩) (atomRight ⟨2942,by decide⟩) := by
  have hs : atomSpan ⟨2942,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2942,by decide⟩ = (⟨16376953,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2942,by decide⟩ = (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2942_0_0j0
  · exact n2942_0_0j1
  · exact n2942_0_0j2
  · exact n2942_0_0j3
  · exact n2942_0_0j4
  · exact n2942_0_0j5
  · exact n2942_0_0j6
  · exact n2942_0_0j7
  · exact n2942_0_0j8
  · exact n2942_0_0j9
  · exact n2942_0_0j10
private theorem n2943_0_0j0 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t0
private theorem n2943_0_0j1 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t1
private theorem n2943_0_0j2 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t2
private theorem n2943_0_0j3 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t3
private theorem n2943_0_0j5 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t5
private theorem n2943_0_0j6 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2943_0_0v (fun _ => activeSpan124) n2943_0_0t6
private theorem n2943_0_0j7 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t7
private theorem n2943_0_0j8 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t8
private theorem n2943_0_0j9 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2943_0_0v (by simp) n2943_0_0t9
private theorem n2943_0_0j4 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2943_valid endpointValue2944_valid endpointPass2943_4
private theorem n2943_0_0j10 : SpanFeatureComponent (atomOwner ⟨2943,by decide⟩) 124 (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2943_valid endpointValue2944_valid endpointPass2943_10
theorem atomReplay2943 : Numerics.SpanFeatureBounds (atomOwner ⟨2943,by decide⟩) (atomSpan ⟨2943,by decide⟩) (atomLeft ⟨2943,by decide⟩) (atomRight ⟨2943,by decide⟩) := by
  have hs : atomSpan ⟨2943,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2943,by decide⟩ = (⟨5659917559,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2943,by decide⟩ = (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2943_0_0j0
  · exact n2943_0_0j1
  · exact n2943_0_0j2
  · exact n2943_0_0j3
  · exact n2943_0_0j4
  · exact n2943_0_0j5
  · exact n2943_0_0j6
  · exact n2943_0_0j7
  · exact n2943_0_0j8
  · exact n2943_0_0j9
  · exact n2943_0_0j10

theorem replayPart91 : CoversIndices AtomReplayed 2912 2944 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2912 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2912
  · intro h
    exact atomReplay2913
  · intro h
    exact atomReplay2914
  · intro h
    exact atomReplay2915
  · intro h
    exact atomReplay2916
  · intro h
    exact atomReplay2917
  · intro h
    exact atomReplay2918
  · intro h
    exact atomReplay2919
  · intro h
    exact atomReplay2920
  · intro h
    exact atomReplay2921
  · intro h
    exact atomReplay2922
  · intro h
    exact atomReplay2923
  · intro h
    exact atomReplay2924
  · intro h
    exact atomReplay2925
  · intro h
    exact atomReplay2926
  · intro h
    exact atomReplay2927
  · intro h
    exact atomReplay2928
  · intro h
    exact atomReplay2929
  · intro h
    exact atomReplay2930
  · intro h
    exact atomReplay2931
  · intro h
    exact atomReplay2932
  · intro h
    exact atomReplay2933
  · intro h
    exact atomReplay2934
  · intro h
    exact atomReplay2935
  · intro h
    exact atomReplay2936
  · intro h
    exact atomReplay2937
  · intro h
    exact atomReplay2938
  · intro h
    exact atomReplay2939
  · intro h
    exact atomReplay2940
  · intro h
    exact atomReplay2941
  · intro h
    exact atomReplay2942
  · intro h
    exact atomReplay2943
end Frankl.CertificateFeature
