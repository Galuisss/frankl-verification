import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part083
import Frankl.CertificateFeatureReplay.Part081
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2656_0_0j0 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t0
private theorem n2656_0_0j1 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t1
private theorem n2656_0_0j2 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t2
private theorem n2656_0_0j3 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t3
private theorem n2656_0_0j5 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t5
private theorem n2656_0_0j6 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2656_0_0v (fun _ => activeSpan124) n2656_0_0t6
private theorem n2656_0_0j7 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t7
private theorem n2656_0_0j8 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t8
private theorem n2656_0_0j9 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2656_0_0v (by simp) n2656_0_0t9
private theorem n2656_0_0j4 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2656_valid endpointValue2657_valid endpointPass2656_4
private theorem n2656_0_0j10 : SpanFeatureComponent (atomOwner ⟨2656,by decide⟩) 124 (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2656_valid endpointValue2657_valid endpointPass2656_10
theorem atomReplay2656 : Numerics.SpanFeatureBounds (atomOwner ⟨2656,by decide⟩) (atomSpan ⟨2656,by decide⟩) (atomLeft ⟨2656,by decide⟩) (atomRight ⟨2656,by decide⟩) := by
  have hs : atomSpan ⟨2656,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2656,by decide⟩ = (⟨3524235389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2656,by decide⟩ = (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2656_0_0j0
  · exact n2656_0_0j1
  · exact n2656_0_0j2
  · exact n2656_0_0j3
  · exact n2656_0_0j4
  · exact n2656_0_0j5
  · exact n2656_0_0j6
  · exact n2656_0_0j7
  · exact n2656_0_0j8
  · exact n2656_0_0j9
  · exact n2656_0_0j10
private theorem n2657_0_0j0 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t0
private theorem n2657_0_0j1 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t1
private theorem n2657_0_0j2 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t2
private theorem n2657_0_0j3 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t3
private theorem n2657_0_0j5 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t5
private theorem n2657_0_0j6 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2657_0_0v (fun _ => activeSpan124) n2657_0_0t6
private theorem n2657_0_0j7 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t7
private theorem n2657_0_0j8 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t8
private theorem n2657_0_0j9 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2657_0_0v (by simp) n2657_0_0t9
private theorem n2657_0_0j4 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2657_valid endpointValue2658_valid endpointPass2657_4
private theorem n2657_0_0j10 : SpanFeatureComponent (atomOwner ⟨2657,by decide⟩) 124 (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) (⟨11013581,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2657_valid endpointValue2658_valid endpointPass2657_10
theorem atomReplay2657 : Numerics.SpanFeatureBounds (atomOwner ⟨2657,by decide⟩) (atomSpan ⟨2657,by decide⟩) (atomLeft ⟨2657,by decide⟩) (atomRight ⟨2657,by decide⟩) := by
  have hs : atomSpan ⟨2657,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2657,by decide⟩ = (⟨1044234267,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2657,by decide⟩ = (⟨11013581,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2657_0_0j0
  · exact n2657_0_0j1
  · exact n2657_0_0j2
  · exact n2657_0_0j3
  · exact n2657_0_0j4
  · exact n2657_0_0j5
  · exact n2657_0_0j6
  · exact n2657_0_0j7
  · exact n2657_0_0j8
  · exact n2657_0_0j9
  · exact n2657_0_0j10
private theorem n2658_0_0j0 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t0
private theorem n2658_0_0j1 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t1
private theorem n2658_0_0j2 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t2
private theorem n2658_0_0j3 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t3
private theorem n2658_0_0j5 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t5
private theorem n2658_0_0j6 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2658_0_0v (fun _ => activeSpan124) n2658_0_0t6
private theorem n2658_0_0j7 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t7
private theorem n2658_0_0j8 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t8
private theorem n2658_0_0j9 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2658_0_0v (by simp) n2658_0_0t9
private theorem n2658_0_0j4 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2658_valid endpointValue2659_valid endpointPass2658_4
private theorem n2658_0_0j10 : SpanFeatureComponent (atomOwner ⟨2658,by decide⟩) 124 (⟨11013581,17694720,by decide,by decide⟩ : ℚ) (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2658_valid endpointValue2659_valid endpointPass2658_10
theorem atomReplay2658 : Numerics.SpanFeatureBounds (atomOwner ⟨2658,by decide⟩) (atomSpan ⟨2658,by decide⟩) (atomLeft ⟨2658,by decide⟩) (atomRight ⟨2658,by decide⟩) := by
  have hs : atomSpan ⟨2658,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2658,by decide⟩ = (⟨11013581,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2658,by decide⟩ = (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2658_0_0j0
  · exact n2658_0_0j1
  · exact n2658_0_0j2
  · exact n2658_0_0j3
  · exact n2658_0_0j4
  · exact n2658_0_0j5
  · exact n2658_0_0j6
  · exact n2658_0_0j7
  · exact n2658_0_0j8
  · exact n2658_0_0j9
  · exact n2658_0_0j10
private theorem n2659_0_0j0 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t0
private theorem n2659_0_0j1 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t1
private theorem n2659_0_0j2 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t2
private theorem n2659_0_0j3 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t3
private theorem n2659_0_0j5 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t5
private theorem n2659_0_0j6 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2659_0_0v (fun _ => activeSpan124) n2659_0_0t6
private theorem n2659_0_0j7 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t7
private theorem n2659_0_0j8 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t8
private theorem n2659_0_0j9 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2659_0_0v (by simp) n2659_0_0t9
private theorem n2659_0_0j4 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2659_valid endpointValue2660_valid endpointPass2659_4
private theorem n2659_0_0j10 : SpanFeatureComponent (atomOwner ⟨2659,by decide⟩) 124 (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) (⟨5221417,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2659_valid endpointValue2660_valid endpointPass2659_10
theorem atomReplay2659 : Numerics.SpanFeatureBounds (atomOwner ⟨2659,by decide⟩) (atomSpan ⟨2659,by decide⟩) (atomLeft ⟨2659,by decide⟩) (atomRight ⟨2659,by decide⟩) := by
  have hs : atomSpan ⟨2659,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2659,by decide⟩ = (⟨28195209559,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2659,by decide⟩ = (⟨5221417,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2659_0_0j0
  · exact n2659_0_0j1
  · exact n2659_0_0j2
  · exact n2659_0_0j3
  · exact n2659_0_0j4
  · exact n2659_0_0j5
  · exact n2659_0_0j6
  · exact n2659_0_0j7
  · exact n2659_0_0j8
  · exact n2659_0_0j9
  · exact n2659_0_0j10
private theorem n2660_0_0j0 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t0
private theorem n2660_0_0j1 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t1
private theorem n2660_0_0j2 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t2
private theorem n2660_0_0j3 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t3
private theorem n2660_0_0j5 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t5
private theorem n2660_0_0j6 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2660_0_0v (fun _ => activeSpan124) n2660_0_0t6
private theorem n2660_0_0j7 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t7
private theorem n2660_0_0j8 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t8
private theorem n2660_0_0j9 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2660_0_0v (by simp) n2660_0_0t9
private theorem n2660_0_0j4 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2660_valid endpointValue2661_valid endpointPass2660_4
private theorem n2660_0_0j10 : SpanFeatureComponent (atomOwner ⟨2660,by decide⟩) 124 (⟨5221417,8388608,by decide,by decide⟩ : ℚ) (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2660_valid endpointValue2661_valid endpointPass2660_10
theorem atomReplay2660 : Numerics.SpanFeatureBounds (atomOwner ⟨2660,by decide⟩) (atomSpan ⟨2660,by decide⟩) (atomLeft ⟨2660,by decide⟩) (atomRight ⟨2660,by decide⟩) := by
  have hs : atomSpan ⟨2660,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2660,by decide⟩ = (⟨5221417,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2660,by decide⟩ = (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2660_0_0j0
  · exact n2660_0_0j1
  · exact n2660_0_0j2
  · exact n2660_0_0j3
  · exact n2660_0_0j4
  · exact n2660_0_0j5
  · exact n2660_0_0j6
  · exact n2660_0_0j7
  · exact n2660_0_0j8
  · exact n2660_0_0j9
  · exact n2660_0_0j10
private theorem n2661_0_0j0 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t0
private theorem n2661_0_0j1 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t1
private theorem n2661_0_0j2 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t2
private theorem n2661_0_0j3 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t3
private theorem n2661_0_0j5 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t5
private theorem n2661_0_0j6 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2661_0_0v (fun _ => activeSpan124) n2661_0_0t6
private theorem n2661_0_0j7 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t7
private theorem n2661_0_0j8 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t8
private theorem n2661_0_0j9 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2661_0_0v (by simp) n2661_0_0t9
private theorem n2661_0_0j4 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2661_valid endpointValue2662_valid endpointPass2661_4
private theorem n2661_0_0j10 : SpanFeatureComponent (atomOwner ⟨2661,by decide⟩) 124 (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) (⟨440570881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2661_valid endpointValue2662_valid endpointPass2661_10
theorem atomReplay2661 : Numerics.SpanFeatureBounds (atomOwner ⟨2661,by decide⟩) (atomSpan ⟨2661,by decide⟩) (atomLeft ⟨2661,by decide⟩) (atomRight ⟨2661,by decide⟩) := by
  have hs : atomSpan ⟨2661,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2661,by decide⟩ = (⟨28196094077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2661,by decide⟩ = (⟨440570881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2661_0_0j0
  · exact n2661_0_0j1
  · exact n2661_0_0j2
  · exact n2661_0_0j3
  · exact n2661_0_0j4
  · exact n2661_0_0j5
  · exact n2661_0_0j6
  · exact n2661_0_0j7
  · exact n2661_0_0j8
  · exact n2661_0_0j9
  · exact n2661_0_0j10
private theorem n2662_0_0j0 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t0
private theorem n2662_0_0j1 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t1
private theorem n2662_0_0j2 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t2
private theorem n2662_0_0j3 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t3
private theorem n2662_0_0j5 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t5
private theorem n2662_0_0j6 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2662_0_0v (fun _ => activeSpan124) n2662_0_0t6
private theorem n2662_0_0j7 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t7
private theorem n2662_0_0j8 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t8
private theorem n2662_0_0j9 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2662_0_0v (by simp) n2662_0_0t9
private theorem n2662_0_0j4 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2662_valid endpointValue2663_valid endpointPass2662_4
private theorem n2662_0_0j10 : SpanFeatureComponent (atomOwner ⟨2662,by decide⟩) 124 (⟨440570881,707788800,by decide,by decide⟩ : ℚ) (⟨208866509,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2662_valid endpointValue2663_valid endpointPass2662_10
theorem atomReplay2662 : Numerics.SpanFeatureBounds (atomOwner ⟨2662,by decide⟩) (atomSpan ⟨2662,by decide⟩) (atomLeft ⟨2662,by decide⟩) (atomRight ⟨2662,by decide⟩) := by
  have hs : atomSpan ⟨2662,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2662,by decide⟩ = (⟨440570881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2662,by decide⟩ = (⟨208866509,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2662_0_0j0
  · exact n2662_0_0j1
  · exact n2662_0_0j2
  · exact n2662_0_0j3
  · exact n2662_0_0j4
  · exact n2662_0_0j5
  · exact n2662_0_0j6
  · exact n2662_0_0j7
  · exact n2662_0_0j8
  · exact n2662_0_0j9
  · exact n2662_0_0j10
private theorem n2663_0_0j0 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t0
private theorem n2663_0_0j1 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t1
private theorem n2663_0_0j2 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t2
private theorem n2663_0_0j3 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t3
private theorem n2663_0_0j5 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t5
private theorem n2663_0_0j6 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2663_0_0v (fun _ => activeSpan124) n2663_0_0t6
private theorem n2663_0_0j7 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t7
private theorem n2663_0_0j8 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t8
private theorem n2663_0_0j9 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2663_0_0v (by simp) n2663_0_0t9
private theorem n2663_0_0j4 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2663_valid endpointValue2664_valid endpointPass2663_4
private theorem n2663_0_0j10 : SpanFeatureComponent (atomOwner ⟨2663,by decide⟩) 124 (⟨208866509,335544320,by decide,by decide⟩ : ℚ) (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2663_valid endpointValue2664_valid endpointPass2663_10
theorem atomReplay2663 : Numerics.SpanFeatureBounds (atomOwner ⟨2663,by decide⟩) (atomSpan ⟨2663,by decide⟩) (atomLeft ⟨2663,by decide⟩) (atomRight ⟨2663,by decide⟩) := by
  have hs : atomSpan ⟨2663,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2663,by decide⟩ = (⟨208866509,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2663,by decide⟩ = (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2663_0_0j0
  · exact n2663_0_0j1
  · exact n2663_0_0j2
  · exact n2663_0_0j3
  · exact n2663_0_0j4
  · exact n2663_0_0j5
  · exact n2663_0_0j6
  · exact n2663_0_0j7
  · exact n2663_0_0j8
  · exact n2663_0_0j9
  · exact n2663_0_0j10
private theorem n2664_0_0j0 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t0
private theorem n2664_0_0j1 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t1
private theorem n2664_0_0j2 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t2
private theorem n2664_0_0j3 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t3
private theorem n2664_0_0j5 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t5
private theorem n2664_0_0j6 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2664_0_0v (fun _ => activeSpan124) n2664_0_0t6
private theorem n2664_0_0j7 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t7
private theorem n2664_0_0j8 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t8
private theorem n2664_0_0j9 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2664_0_0v (by simp) n2664_0_0t9
private theorem n2664_0_0j4 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2664_valid endpointValue2665_valid endpointPass2664_4
private theorem n2664_0_0j10 : SpanFeatureComponent (atomOwner ⟨2664,by decide⟩) 124 (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2664_valid endpointValue2665_valid endpointPass2664_10
theorem atomReplay2664 : Numerics.SpanFeatureBounds (atomOwner ⟨2664,by decide⟩) (atomSpan ⟨2664,by decide⟩) (atomLeft ⟨2664,by decide⟩) (atomRight ⟨2664,by decide⟩) := by
  have hs : atomSpan ⟨2664,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2664,by decide⟩ = (⟨3524677633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2664,by decide⟩ = (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2664_0_0j0
  · exact n2664_0_0j1
  · exact n2664_0_0j2
  · exact n2664_0_0j3
  · exact n2664_0_0j4
  · exact n2664_0_0j5
  · exact n2664_0_0j6
  · exact n2664_0_0j7
  · exact n2664_0_0j8
  · exact n2664_0_0j9
  · exact n2664_0_0j10
private theorem n2665_0_0j0 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t0
private theorem n2665_0_0j1 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t1
private theorem n2665_0_0j2 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t2
private theorem n2665_0_0j3 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t3
private theorem n2665_0_0j5 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t5
private theorem n2665_0_0j6 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2665_0_0v (fun _ => activeSpan124) n2665_0_0t6
private theorem n2665_0_0j7 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t7
private theorem n2665_0_0j8 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t8
private theorem n2665_0_0j9 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2665_0_0v (by simp) n2665_0_0t9
private theorem n2665_0_0j4 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2665_valid endpointValue2666_valid endpointPass2665_4
private theorem n2665_0_0j10 : SpanFeatureComponent (atomOwner ⟨2665,by decide⟩) 124 (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) (⟨249,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2665_valid endpointValue2666_valid endpointPass2665_10
theorem atomReplay2665 : Numerics.SpanFeatureBounds (atomOwner ⟨2665,by decide⟩) (atomSpan ⟨2665,by decide⟩) (atomLeft ⟨2665,by decide⟩) (atomRight ⟨2665,by decide⟩) := by
  have hs : atomSpan ⟨2665,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2665,by decide⟩ = (⟨1127914537,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2665,by decide⟩ = (⟨249,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2665_0_0j0
  · exact n2665_0_0j1
  · exact n2665_0_0j2
  · exact n2665_0_0j3
  · exact n2665_0_0j4
  · exact n2665_0_0j5
  · exact n2665_0_0j6
  · exact n2665_0_0j7
  · exact n2665_0_0j8
  · exact n2665_0_0j9
  · exact n2665_0_0j10
private theorem n2666_0_0j0 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t0
private theorem n2666_0_0j1 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t1
private theorem n2666_0_0j2 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t2
private theorem n2666_0_0j3 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t3
private theorem n2666_0_0j5 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t5
private theorem n2666_0_0j6 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2666_0_0v (fun _ => activeSpan124) n2666_0_0t6
private theorem n2666_0_0j7 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t7
private theorem n2666_0_0j8 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t8
private theorem n2666_0_0j9 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2666_0_0v (by simp) n2666_0_0t9
private theorem n2666_0_0j4 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2666_valid endpointValue2667_valid endpointPass2666_4
private theorem n2666_0_0j10 : SpanFeatureComponent (atomOwner ⟨2666,by decide⟩) 124 (⟨249,400,by decide,by decide⟩ : ℚ) (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2666_valid endpointValue2667_valid endpointPass2666_10
theorem atomReplay2666 : Numerics.SpanFeatureBounds (atomOwner ⟨2666,by decide⟩) (atomSpan ⟨2666,by decide⟩) (atomLeft ⟨2666,by decide⟩) (atomRight ⟨2666,by decide⟩) := by
  have hs : atomSpan ⟨2666,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2666,by decide⟩ = (⟨249,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2666,by decide⟩ = (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2666_0_0j0
  · exact n2666_0_0j1
  · exact n2666_0_0j2
  · exact n2666_0_0j3
  · exact n2666_0_0j4
  · exact n2666_0_0j5
  · exact n2666_0_0j6
  · exact n2666_0_0j7
  · exact n2666_0_0j8
  · exact n2666_0_0j9
  · exact n2666_0_0j10
private theorem n2667_0_0j0 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t0
private theorem n2667_0_0j1 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t1
private theorem n2667_0_0j2 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t2
private theorem n2667_0_0j3 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t3
private theorem n2667_0_0j5 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t5
private theorem n2667_0_0j6 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2667_0_0v (fun _ => activeSpan124) n2667_0_0t6
private theorem n2667_0_0j7 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t7
private theorem n2667_0_0j8 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t8
private theorem n2667_0_0j9 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2667_0_0v (by simp) n2667_0_0t9
private theorem n2667_0_0j4 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2667_valid endpointValue2668_valid endpointPass2667_4
private theorem n2667_0_0j10 : SpanFeatureComponent (atomOwner ⟨2667,by decide⟩) 124 (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2667_valid endpointValue2668_valid endpointPass2667_10
theorem atomReplay2667 : Numerics.SpanFeatureBounds (atomOwner ⟨2667,by decide⟩) (atomSpan ⟨2667,by decide⟩) (atomLeft ⟨2667,by decide⟩) (atomRight ⟨2667,by decide⟩) := by
  have hs : atomSpan ⟨2667,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2667,by decide⟩ = (⟨28198748159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2667,by decide⟩ = (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2667_0_0j0
  · exact n2667_0_0j1
  · exact n2667_0_0j2
  · exact n2667_0_0j3
  · exact n2667_0_0j4
  · exact n2667_0_0j5
  · exact n2667_0_0j6
  · exact n2667_0_0j7
  · exact n2667_0_0j8
  · exact n2667_0_0j9
  · exact n2667_0_0j10
private theorem n2668_0_0j0 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t0
private theorem n2668_0_0j1 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t1
private theorem n2668_0_0j2 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t2
private theorem n2668_0_0j3 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t3
private theorem n2668_0_0j5 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t5
private theorem n2668_0_0j6 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2668_0_0v (fun _ => activeSpan124) n2668_0_0t6
private theorem n2668_0_0j7 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t7
private theorem n2668_0_0j8 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t8
private theorem n2668_0_0j9 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2668_0_0v (by simp) n2668_0_0t9
private theorem n2668_0_0j4 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2668_valid endpointValue2669_valid endpointPass2668_4
private theorem n2668_0_0j10 : SpanFeatureComponent (atomOwner ⟨2668,by decide⟩) 124 (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2668_valid endpointValue2669_valid endpointPass2668_10
theorem atomReplay2668 : Numerics.SpanFeatureBounds (atomOwner ⟨2668,by decide⟩) (atomSpan ⟨2668,by decide⟩) (atomLeft ⟨2668,by decide⟩) (atomRight ⟨2668,by decide⟩) := by
  have hs : atomSpan ⟨2668,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2668,by decide⟩ = (⟨704979763,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2668,by decide⟩ = (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2668_0_0j0
  · exact n2668_0_0j1
  · exact n2668_0_0j2
  · exact n2668_0_0j3
  · exact n2668_0_0j4
  · exact n2668_0_0j5
  · exact n2668_0_0j6
  · exact n2668_0_0j7
  · exact n2668_0_0j8
  · exact n2668_0_0j9
  · exact n2668_0_0j10
private theorem n2669_0_0j0 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t0
private theorem n2669_0_0j1 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t1
private theorem n2669_0_0j2 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t2
private theorem n2669_0_0j3 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t3
private theorem n2669_0_0j5 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t5
private theorem n2669_0_0j6 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2669_0_0v (fun _ => activeSpan124) n2669_0_0t6
private theorem n2669_0_0j7 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t7
private theorem n2669_0_0j8 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t8
private theorem n2669_0_0j9 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2669_0_0v (by simp) n2669_0_0t9
private theorem n2669_0_0j4 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2669_valid endpointValue2670_valid endpointPass2669_4
private theorem n2669_0_0j10 : SpanFeatureComponent (atomOwner ⟨2669,by decide⟩) 124 (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) (⟨17625047,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2669_valid endpointValue2670_valid endpointPass2669_10
theorem atomReplay2669 : Numerics.SpanFeatureBounds (atomOwner ⟨2669,by decide⟩) (atomSpan ⟨2669,by decide⟩) (atomLeft ⟨2669,by decide⟩) (atomRight ⟨2669,by decide⟩) := by
  have hs : atomSpan ⟨2669,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2669,by decide⟩ = (⟨1044430847,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2669,by decide⟩ = (⟨17625047,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2669_0_0j0
  · exact n2669_0_0j1
  · exact n2669_0_0j2
  · exact n2669_0_0j3
  · exact n2669_0_0j4
  · exact n2669_0_0j5
  · exact n2669_0_0j6
  · exact n2669_0_0j7
  · exact n2669_0_0j8
  · exact n2669_0_0j9
  · exact n2669_0_0j10
private theorem n2670_0_0j0 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t0
private theorem n2670_0_0j1 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t1
private theorem n2670_0_0j2 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t2
private theorem n2670_0_0j3 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t3
private theorem n2670_0_0j5 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t5
private theorem n2670_0_0j6 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2670_0_0v (fun _ => activeSpan124) n2670_0_0t6
private theorem n2670_0_0j7 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t7
private theorem n2670_0_0j8 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t8
private theorem n2670_0_0j9 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2670_0_0v (by simp) n2670_0_0t9
private theorem n2670_0_0j4 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2670_valid endpointValue2671_valid endpointPass2670_4
private theorem n2670_0_0j10 : SpanFeatureComponent (atomOwner ⟨2670,by decide⟩) 124 (⟨17625047,28311552,by decide,by decide⟩ : ℚ) (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2670_valid endpointValue2671_valid endpointPass2670_10
theorem atomReplay2670 : Numerics.SpanFeatureBounds (atomOwner ⟨2670,by decide⟩) (atomSpan ⟨2670,by decide⟩) (atomLeft ⟨2670,by decide⟩) (atomRight ⟨2670,by decide⟩) := by
  have hs : atomSpan ⟨2670,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2670,by decide⟩ = (⟨17625047,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2670,by decide⟩ = (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2670_0_0j0
  · exact n2670_0_0j1
  · exact n2670_0_0j2
  · exact n2670_0_0j3
  · exact n2670_0_0j4
  · exact n2670_0_0j5
  · exact n2670_0_0j6
  · exact n2670_0_0j7
  · exact n2670_0_0j8
  · exact n2670_0_0j9
  · exact n2670_0_0j10
private theorem n2671_0_0j0 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t0
private theorem n2671_0_0j1 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t1
private theorem n2671_0_0j2 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t2
private theorem n2671_0_0j3 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t3
private theorem n2671_0_0j5 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t5
private theorem n2671_0_0j6 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2671_0_0v (fun _ => activeSpan124) n2671_0_0t6
private theorem n2671_0_0j7 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t7
private theorem n2671_0_0j8 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t8
private theorem n2671_0_0j9 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2671_0_0v (by simp) n2671_0_0t9
private theorem n2671_0_0j4 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2671_valid endpointValue2672_valid endpointPass2671_4
private theorem n2671_0_0j10 : SpanFeatureComponent (atomOwner ⟨2671,by decide⟩) 124 (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) (⟨130559999,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2671_valid endpointValue2672_valid endpointPass2671_10
theorem atomReplay2671 : Numerics.SpanFeatureBounds (atomOwner ⟨2671,by decide⟩) (atomSpan ⟨2671,by decide⟩) (atomLeft ⟨2671,by decide⟩) (atomRight ⟨2671,by decide⟩) := by
  have hs : atomSpan ⟨2671,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2671,by decide⟩ = (⟨28200517507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2671,by decide⟩ = (⟨130559999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2671_0_0j0
  · exact n2671_0_0j1
  · exact n2671_0_0j2
  · exact n2671_0_0j3
  · exact n2671_0_0j4
  · exact n2671_0_0j5
  · exact n2671_0_0j6
  · exact n2671_0_0j7
  · exact n2671_0_0j8
  · exact n2671_0_0j9
  · exact n2671_0_0j10
private theorem n2672_0_0j0 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t0
private theorem n2672_0_0j1 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t1
private theorem n2672_0_0j2 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t2
private theorem n2672_0_0j3 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t3
private theorem n2672_0_0j5 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t5
private theorem n2672_0_0j6 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2672_0_0v (fun _ => activeSpan124) n2672_0_0t6
private theorem n2672_0_0j7 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t7
private theorem n2672_0_0j8 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t8
private theorem n2672_0_0j9 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2672_0_0v (by simp) n2672_0_0t9
private theorem n2672_0_0j4 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2672_valid endpointValue2673_valid endpointPass2672_4
private theorem n2672_0_0j10 : SpanFeatureComponent (atomOwner ⟨2672,by decide⟩) 124 (⟨130559999,209715200,by decide,by decide⟩ : ℚ) (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2672_valid endpointValue2673_valid endpointPass2672_10
theorem atomReplay2672 : Numerics.SpanFeatureBounds (atomOwner ⟨2672,by decide⟩) (atomSpan ⟨2672,by decide⟩) (atomLeft ⟨2672,by decide⟩) (atomRight ⟨2672,by decide⟩) := by
  have hs : atomSpan ⟨2672,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2672,by decide⟩ = (⟨130559999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2672,by decide⟩ = (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2672_0_0j0
  · exact n2672_0_0j1
  · exact n2672_0_0j2
  · exact n2672_0_0j3
  · exact n2672_0_0j4
  · exact n2672_0_0j5
  · exact n2672_0_0j6
  · exact n2672_0_0j7
  · exact n2672_0_0j8
  · exact n2672_0_0j9
  · exact n2672_0_0j10
private theorem n2673_0_0j0 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t0
private theorem n2673_0_0j1 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t1
private theorem n2673_0_0j2 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t2
private theorem n2673_0_0j3 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t3
private theorem n2673_0_0j5 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t5
private theorem n2673_0_0j6 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2673_0_0v (fun _ => activeSpan124) n2673_0_0t6
private theorem n2673_0_0j7 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t7
private theorem n2673_0_0j8 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t8
private theorem n2673_0_0j9 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2673_0_0v (by simp) n2673_0_0t9
private theorem n2673_0_0j4 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2673_valid endpointValue2674_valid endpointPass2673_4
private theorem n2673_0_0j10 : SpanFeatureComponent (atomOwner ⟨2673,by decide⟩) 124 (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) (⟨55081727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2673_valid endpointValue2674_valid endpointPass2673_10
theorem atomReplay2673 : Numerics.SpanFeatureBounds (atomOwner ⟨2673,by decide⟩) (atomSpan ⟨2673,by decide⟩) (atomLeft ⟨2673,by decide⟩) (atomRight ⟨2673,by decide⟩) := by
  have hs : atomSpan ⟨2673,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2673,by decide⟩ = (⟨1128056081,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2673,by decide⟩ = (⟨55081727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2673_0_0j0
  · exact n2673_0_0j1
  · exact n2673_0_0j2
  · exact n2673_0_0j3
  · exact n2673_0_0j4
  · exact n2673_0_0j5
  · exact n2673_0_0j6
  · exact n2673_0_0j7
  · exact n2673_0_0j8
  · exact n2673_0_0j9
  · exact n2673_0_0j10
private theorem n2674_0_0j0 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t0
private theorem n2674_0_0j1 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t1
private theorem n2674_0_0j2 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t2
private theorem n2674_0_0j3 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t3
private theorem n2674_0_0j5 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t5
private theorem n2674_0_0j6 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2674_0_0v (fun _ => activeSpan124) n2674_0_0t6
private theorem n2674_0_0j7 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t7
private theorem n2674_0_0j8 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t8
private theorem n2674_0_0j9 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2674_0_0v (by simp) n2674_0_0t9
private theorem n2674_0_0j4 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2674_valid endpointValue2675_valid endpointPass2674_4
private theorem n2674_0_0j10 : SpanFeatureComponent (atomOwner ⟨2674,by decide⟩) 124 (⟨55081727,88473600,by decide,by decide⟩ : ℚ) (⟨41781165,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2674_valid endpointValue2675_valid endpointPass2674_10
theorem atomReplay2674 : Numerics.SpanFeatureBounds (atomOwner ⟨2674,by decide⟩) (atomSpan ⟨2674,by decide⟩) (atomLeft ⟨2674,by decide⟩) (atomRight ⟨2674,by decide⟩) := by
  have hs : atomSpan ⟨2674,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2674,by decide⟩ = (⟨55081727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2674,by decide⟩ = (⟨41781165,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2674_0_0j0
  · exact n2674_0_0j1
  · exact n2674_0_0j2
  · exact n2674_0_0j3
  · exact n2674_0_0j4
  · exact n2674_0_0j5
  · exact n2674_0_0j6
  · exact n2674_0_0j7
  · exact n2674_0_0j8
  · exact n2674_0_0j9
  · exact n2674_0_0j10
private theorem n2675_0_0j0 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t0
private theorem n2675_0_0j1 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t1
private theorem n2675_0_0j2 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t2
private theorem n2675_0_0j3 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t3
private theorem n2675_0_0j5 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t5
private theorem n2675_0_0j6 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2675_0_0v (fun _ => activeSpan124) n2675_0_0t6
private theorem n2675_0_0j7 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t7
private theorem n2675_0_0j8 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t8
private theorem n2675_0_0j9 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2675_0_0v (by simp) n2675_0_0t9
private theorem n2675_0_0j4 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2675_valid endpointValue2676_valid endpointPass2675_4
private theorem n2675_0_0j10 : SpanFeatureComponent (atomOwner ⟨2675,by decide⟩) 124 (⟨41781165,67108864,by decide,by decide⟩ : ℚ) (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2675_valid endpointValue2676_valid endpointPass2675_10
theorem atomReplay2675 : Numerics.SpanFeatureBounds (atomOwner ⟨2675,by decide⟩) (atomSpan ⟨2675,by decide⟩) (atomLeft ⟨2675,by decide⟩) (atomRight ⟨2675,by decide⟩) := by
  have hs : atomSpan ⟨2675,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2675,by decide⟩ = (⟨41781165,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2675,by decide⟩ = (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2675_0_0j0
  · exact n2675_0_0j1
  · exact n2675_0_0j2
  · exact n2675_0_0j3
  · exact n2675_0_0j4
  · exact n2675_0_0j5
  · exact n2675_0_0j6
  · exact n2675_0_0j7
  · exact n2675_0_0j8
  · exact n2675_0_0j9
  · exact n2675_0_0j10
private theorem n2676_0_0j0 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t0
private theorem n2676_0_0j1 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t1
private theorem n2676_0_0j2 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t2
private theorem n2676_0_0j3 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t3
private theorem n2676_0_0j5 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t5
private theorem n2676_0_0j6 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2676_0_0v (fun _ => activeSpan124) n2676_0_0t6
private theorem n2676_0_0j7 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t7
private theorem n2676_0_0j8 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t8
private theorem n2676_0_0j9 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2676_0_0v (by simp) n2676_0_0t9
private theorem n2676_0_0j4 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2676_valid endpointValue2677_valid endpointPass2676_4
private theorem n2676_0_0j10 : SpanFeatureComponent (atomOwner ⟨2676,by decide⟩) 124 (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2676_valid endpointValue2677_valid endpointPass2676_10
theorem atomReplay2676 : Numerics.SpanFeatureBounds (atomOwner ⟨2676,by decide⟩) (atomSpan ⟨2676,by decide⟩) (atomLeft ⟨2676,by decide⟩) (atomRight ⟨2676,by decide⟩) := by
  have hs : atomSpan ⟨2676,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2676,by decide⟩ = (⟨3525341059,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2676,by decide⟩ = (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2676_0_0j0
  · exact n2676_0_0j1
  · exact n2676_0_0j2
  · exact n2676_0_0j3
  · exact n2676_0_0j4
  · exact n2676_0_0j5
  · exact n2676_0_0j6
  · exact n2676_0_0j7
  · exact n2676_0_0j8
  · exact n2676_0_0j9
  · exact n2676_0_0j10
private theorem n2677_0_0j0 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t0
private theorem n2677_0_0j1 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t1
private theorem n2677_0_0j2 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t2
private theorem n2677_0_0j3 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t3
private theorem n2677_0_0j5 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t5
private theorem n2677_0_0j6 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2677_0_0v (fun _ => activeSpan124) n2677_0_0t6
private theorem n2677_0_0j7 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t7
private theorem n2677_0_0j8 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t8
private theorem n2677_0_0j9 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2677_0_0v (by simp) n2677_0_0t9
private theorem n2677_0_0j4 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2677_valid endpointValue2678_valid endpointPass2677_4
private theorem n2677_0_0j10 : SpanFeatureComponent (atomOwner ⟨2677,by decide⟩) 124 (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) (⟨3264307,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2677_valid endpointValue2678_valid endpointPass2677_10
theorem atomReplay2677 : Numerics.SpanFeatureBounds (atomOwner ⟨2677,by decide⟩) (atomSpan ⟨2677,by decide⟩) (atomLeft ⟨2677,by decide⟩) (atomRight ⟨2677,by decide⟩) := by
  have hs : atomSpan ⟨2677,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2677,by decide⟩ = (⟨28203170509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2677,by decide⟩ = (⟨3264307,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2677_0_0j0
  · exact n2677_0_0j1
  · exact n2677_0_0j2
  · exact n2677_0_0j3
  · exact n2677_0_0j4
  · exact n2677_0_0j5
  · exact n2677_0_0j6
  · exact n2677_0_0j7
  · exact n2677_0_0j8
  · exact n2677_0_0j9
  · exact n2677_0_0j10
private theorem n2678_0_0j0 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t0
private theorem n2678_0_0j1 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t1
private theorem n2678_0_0j2 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t2
private theorem n2678_0_0j3 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t3
private theorem n2678_0_0j5 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t5
private theorem n2678_0_0j6 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2678_0_0v (fun _ => activeSpan124) n2678_0_0t6
private theorem n2678_0_0j7 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t7
private theorem n2678_0_0j8 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t8
private theorem n2678_0_0j9 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2678_0_0v (by simp) n2678_0_0t9
private theorem n2678_0_0j4 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2678_valid endpointValue2679_valid endpointPass2678_4
private theorem n2678_0_0j10 : SpanFeatureComponent (atomOwner ⟨2678,by decide⟩) 124 (⟨3264307,5242880,by decide,by decide⟩ : ℚ) (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2678_valid endpointValue2679_valid endpointPass2678_10
theorem atomReplay2678 : Numerics.SpanFeatureBounds (atomOwner ⟨2678,by decide⟩) (atomSpan ⟨2678,by decide⟩) (atomLeft ⟨2678,by decide⟩) (atomRight ⟨2678,by decide⟩) := by
  have hs : atomSpan ⟨2678,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2678,by decide⟩ = (⟨3264307,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2678,by decide⟩ = (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2678_0_0j0
  · exact n2678_0_0j1
  · exact n2678_0_0j2
  · exact n2678_0_0j3
  · exact n2678_0_0j4
  · exact n2678_0_0j5
  · exact n2678_0_0j6
  · exact n2678_0_0j7
  · exact n2678_0_0j8
  · exact n2678_0_0j9
  · exact n2678_0_0j10
private theorem n2679_0_0j0 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t0
private theorem n2679_0_0j1 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t1
private theorem n2679_0_0j2 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t2
private theorem n2679_0_0j3 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t3
private theorem n2679_0_0j5 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t5
private theorem n2679_0_0j6 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2679_0_0v (fun _ => activeSpan124) n2679_0_0t6
private theorem n2679_0_0j7 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t7
private theorem n2679_0_0j8 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t8
private theorem n2679_0_0j9 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2679_0_0v (by simp) n2679_0_0t9
private theorem n2679_0_0j4 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2679_valid endpointValue2680_valid endpointPass2679_4
private theorem n2679_0_0j10 : SpanFeatureComponent (atomOwner ⟨2679,by decide⟩) 124 (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) (⟨141022481,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2679_valid endpointValue2680_valid endpointPass2679_10
theorem atomReplay2679 : Numerics.SpanFeatureBounds (atomOwner ⟨2679,by decide⟩) (atomSpan ⟨2679,by decide⟩) (atomLeft ⟨2679,by decide⟩) (atomRight ⟨2679,by decide⟩) := by
  have hs : atomSpan ⟨2679,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2679,by decide⟩ = (⟨28204054379,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2679,by decide⟩ = (⟨141022481,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2679_0_0j0
  · exact n2679_0_0j1
  · exact n2679_0_0j2
  · exact n2679_0_0j3
  · exact n2679_0_0j4
  · exact n2679_0_0j5
  · exact n2679_0_0j6
  · exact n2679_0_0j7
  · exact n2679_0_0j8
  · exact n2679_0_0j9
  · exact n2679_0_0j10
private theorem n2680_0_0j0 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t0
private theorem n2680_0_0j1 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t1
private theorem n2680_0_0j2 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t2
private theorem n2680_0_0j3 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t3
private theorem n2680_0_0j5 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t5
private theorem n2680_0_0j6 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2680_0_0v (fun _ => activeSpan124) n2680_0_0t6
private theorem n2680_0_0j7 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t7
private theorem n2680_0_0j8 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t8
private theorem n2680_0_0j9 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2680_0_0v (by simp) n2680_0_0t9
private theorem n2680_0_0j4 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2680_valid endpointValue2681_valid endpointPass2680_4
private theorem n2680_0_0j10 : SpanFeatureComponent (atomOwner ⟨2680,by decide⟩) 124 (⟨141022481,226492416,by decide,by decide⟩ : ℚ) (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2680_valid endpointValue2681_valid endpointPass2680_10
theorem atomReplay2680 : Numerics.SpanFeatureBounds (atomOwner ⟨2680,by decide⟩) (atomSpan ⟨2680,by decide⟩) (atomLeft ⟨2680,by decide⟩) (atomRight ⟨2680,by decide⟩) := by
  have hs : atomSpan ⟨2680,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2680,by decide⟩ = (⟨141022481,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2680,by decide⟩ = (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2680_0_0j0
  · exact n2680_0_0j1
  · exact n2680_0_0j2
  · exact n2680_0_0j3
  · exact n2680_0_0j4
  · exact n2680_0_0j5
  · exact n2680_0_0j6
  · exact n2680_0_0j7
  · exact n2680_0_0j8
  · exact n2680_0_0j9
  · exact n2680_0_0j10
private theorem n2681_0_0j0 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t0
private theorem n2681_0_0j1 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t1
private theorem n2681_0_0j2 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t2
private theorem n2681_0_0j3 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t3
private theorem n2681_0_0j5 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t5
private theorem n2681_0_0j6 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2681_0_0v (fun _ => activeSpan124) n2681_0_0t6
private theorem n2681_0_0j7 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t7
private theorem n2681_0_0j8 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t8
private theorem n2681_0_0j9 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2681_0_0v (by simp) n2681_0_0t9
private theorem n2681_0_0j4 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2681_valid endpointValue2682_valid endpointPass2681_4
private theorem n2681_0_0j10 : SpanFeatureComponent (atomOwner ⟨2681,by decide⟩) 124 (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) (⟨6886079,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2681_valid endpointValue2682_valid endpointPass2681_10
theorem atomReplay2681 : Numerics.SpanFeatureBounds (atomOwner ⟨2681,by decide⟩) (atomSpan ⟨2681,by decide⟩) (atomLeft ⟨2681,by decide⟩) (atomRight ⟨2681,by decide⟩) := by
  have hs : atomSpan ⟨2681,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2681,by decide⟩ = (⟨1044627331,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2681,by decide⟩ = (⟨6886079,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2681_0_0j0
  · exact n2681_0_0j1
  · exact n2681_0_0j2
  · exact n2681_0_0j3
  · exact n2681_0_0j4
  · exact n2681_0_0j5
  · exact n2681_0_0j6
  · exact n2681_0_0j7
  · exact n2681_0_0j8
  · exact n2681_0_0j9
  · exact n2681_0_0j10
private theorem n2682_0_0j0 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t0
private theorem n2682_0_0j1 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t1
private theorem n2682_0_0j2 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t2
private theorem n2682_0_0j3 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t3
private theorem n2682_0_0j5 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t5
private theorem n2682_0_0j6 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2682_0_0v (fun _ => activeSpan124) n2682_0_0t6
private theorem n2682_0_0j7 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t7
private theorem n2682_0_0j8 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t8
private theorem n2682_0_0j9 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2682_0_0v (by simp) n2682_0_0t9
private theorem n2682_0_0j4 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2682_valid endpointValue2683_valid endpointPass2682_4
private theorem n2682_0_0j10 : SpanFeatureComponent (atomOwner ⟨2682,by decide⟩) 124 (⟨6886079,11059200,by decide,by decide⟩ : ℚ) (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2682_valid endpointValue2683_valid endpointPass2682_10
theorem atomReplay2682 : Numerics.SpanFeatureBounds (atomOwner ⟨2682,by decide⟩) (atomSpan ⟨2682,by decide⟩) (atomLeft ⟨2682,by decide⟩) (atomRight ⟨2682,by decide⟩) := by
  have hs : atomSpan ⟨2682,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2682,by decide⟩ = (⟨6886079,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2682,by decide⟩ = (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2682_0_0j0
  · exact n2682_0_0j1
  · exact n2682_0_0j2
  · exact n2682_0_0j3
  · exact n2682_0_0j4
  · exact n2682_0_0j5
  · exact n2682_0_0j6
  · exact n2682_0_0j7
  · exact n2682_0_0j8
  · exact n2682_0_0j9
  · exact n2682_0_0j10
private theorem n2683_0_0j0 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t0
private theorem n2683_0_0j1 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t1
private theorem n2683_0_0j2 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t2
private theorem n2683_0_0j3 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t3
private theorem n2683_0_0j5 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t5
private theorem n2683_0_0j6 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2683_0_0v (fun _ => activeSpan124) n2683_0_0t6
private theorem n2683_0_0j7 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t7
private theorem n2683_0_0j8 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t8
private theorem n2683_0_0j9 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2683_0_0v (by simp) n2683_0_0t9
private theorem n2683_0_0j4 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2683_valid endpointValue2684_valid endpointPass2683_4
private theorem n2683_0_0j10 : SpanFeatureComponent (atomOwner ⟨2683,by decide⟩) 124 (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) (⟨130584549,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2683_valid endpointValue2684_valid endpointPass2683_10
theorem atomReplay2683 : Numerics.SpanFeatureBounds (atomOwner ⟨2683,by decide⟩) (atomSpan ⟨2683,by decide⟩) (atomLeft ⟨2683,by decide⟩) (atomRight ⟨2683,by decide⟩) := by
  have hs : atomSpan ⟨2683,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2683,by decide⟩ = (⟨5641164227,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2683,by decide⟩ = (⟨130584549,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2683_0_0j0
  · exact n2683_0_0j1
  · exact n2683_0_0j2
  · exact n2683_0_0j3
  · exact n2683_0_0j4
  · exact n2683_0_0j5
  · exact n2683_0_0j6
  · exact n2683_0_0j7
  · exact n2683_0_0j8
  · exact n2683_0_0j9
  · exact n2683_0_0j10
private theorem n2684_0_0j0 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t0
private theorem n2684_0_0j1 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t1
private theorem n2684_0_0j2 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t2
private theorem n2684_0_0j3 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t3
private theorem n2684_0_0j5 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t5
private theorem n2684_0_0j6 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2684_0_0v (fun _ => activeSpan124) n2684_0_0t6
private theorem n2684_0_0j7 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t7
private theorem n2684_0_0j8 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t8
private theorem n2684_0_0j9 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2684_0_0v (by simp) n2684_0_0t9
private theorem n2684_0_0j4 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2684_valid endpointValue2685_valid endpointPass2684_4
private theorem n2684_0_0j10 : SpanFeatureComponent (atomOwner ⟨2684,by decide⟩) 124 (⟨130584549,209715200,by decide,by decide⟩ : ℚ) (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2684_valid endpointValue2685_valid endpointPass2684_10
theorem atomReplay2684 : Numerics.SpanFeatureBounds (atomOwner ⟨2684,by decide⟩) (atomSpan ⟨2684,by decide⟩) (atomLeft ⟨2684,by decide⟩) (atomRight ⟨2684,by decide⟩) := by
  have hs : atomSpan ⟨2684,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2684,by decide⟩ = (⟨130584549,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2684,by decide⟩ = (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2684_0_0j0
  · exact n2684_0_0j1
  · exact n2684_0_0j2
  · exact n2684_0_0j3
  · exact n2684_0_0j4
  · exact n2684_0_0j5
  · exact n2684_0_0j6
  · exact n2684_0_0j7
  · exact n2684_0_0j8
  · exact n2684_0_0j9
  · exact n2684_0_0j10
private theorem n2685_0_0j0 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t0
private theorem n2685_0_0j1 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t1
private theorem n2685_0_0j2 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t2
private theorem n2685_0_0j3 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t3
private theorem n2685_0_0j5 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t5
private theorem n2685_0_0j6 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2685_0_0v (fun _ => activeSpan124) n2685_0_0t6
private theorem n2685_0_0j7 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t7
private theorem n2685_0_0j8 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t8
private theorem n2685_0_0j9 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2685_0_0v (by simp) n2685_0_0t9
private theorem n2685_0_0j4 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2685_valid endpointValue2686_valid endpointPass2685_4
private theorem n2685_0_0j10 : SpanFeatureComponent (atomOwner ⟨2685,by decide⟩) 124 (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) (⟨440736643,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2685_valid endpointValue2686_valid endpointPass2685_10
theorem atomReplay2685 : Numerics.SpanFeatureBounds (atomOwner ⟨2685,by decide⟩) (atomSpan ⟨2685,by decide⟩) (atomLeft ⟨2685,by decide⟩) (atomRight ⟨2685,by decide⟩) := by
  have hs : atomSpan ⟨2685,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2685,by decide⟩ = (⟨1128268157,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2685,by decide⟩ = (⟨440736643,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2685_0_0j0
  · exact n2685_0_0j1
  · exact n2685_0_0j2
  · exact n2685_0_0j3
  · exact n2685_0_0j4
  · exact n2685_0_0j5
  · exact n2685_0_0j6
  · exact n2685_0_0j7
  · exact n2685_0_0j8
  · exact n2685_0_0j9
  · exact n2685_0_0j10
private theorem n2686_0_0j0 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t0
private theorem n2686_0_0j1 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t1
private theorem n2686_0_0j2 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t2
private theorem n2686_0_0j3 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t3
private theorem n2686_0_0j5 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t5
private theorem n2686_0_0j6 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2686_0_0v (fun _ => activeSpan124) n2686_0_0t6
private theorem n2686_0_0j7 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t7
private theorem n2686_0_0j8 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t8
private theorem n2686_0_0j9 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2686_0_0v (by simp) n2686_0_0t9
private theorem n2686_0_0j4 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2686_valid endpointValue2687_valid endpointPass2686_4
private theorem n2686_0_0j10 : SpanFeatureComponent (atomOwner ⟨2686,by decide⟩) 124 (⟨440736643,707788800,by decide,by decide⟩ : ℚ) (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2686_valid endpointValue2687_valid endpointPass2686_10
theorem atomReplay2686 : Numerics.SpanFeatureBounds (atomOwner ⟨2686,by decide⟩) (atomSpan ⟨2686,by decide⟩) (atomLeft ⟨2686,by decide⟩) (atomRight ⟨2686,by decide⟩) := by
  have hs : atomSpan ⟨2686,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2686,by decide⟩ = (⟨440736643,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2686,by decide⟩ = (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2686_0_0j0
  · exact n2686_0_0j1
  · exact n2686_0_0j2
  · exact n2686_0_0j3
  · exact n2686_0_0j4
  · exact n2686_0_0j5
  · exact n2686_0_0j6
  · exact n2686_0_0j7
  · exact n2686_0_0j8
  · exact n2686_0_0j9
  · exact n2686_0_0j10
private theorem n2687_0_0j0 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t0
private theorem n2687_0_0j1 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t1
private theorem n2687_0_0j2 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t2
private theorem n2687_0_0j3 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t3
private theorem n2687_0_0j5 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t5
private theorem n2687_0_0j6 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2687_0_0v (fun _ => activeSpan124) n2687_0_0t6
private theorem n2687_0_0j7 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t7
private theorem n2687_0_0j8 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t8
private theorem n2687_0_0j9 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2687_0_0v (by simp) n2687_0_0t9
private theorem n2687_0_0j4 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2687_valid endpointValue2688_valid endpointPass2687_4
private theorem n2687_0_0j10 : SpanFeatureComponent (atomOwner ⟨2687,by decide⟩) 124 (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2687_valid endpointValue2688_valid endpointPass2687_10
theorem atomReplay2687 : Numerics.SpanFeatureBounds (atomOwner ⟨2687,by decide⟩) (atomSpan ⟨2687,by decide⟩) (atomLeft ⟨2687,by decide⟩) (atomRight ⟨2687,by decide⟩) := by
  have hs : atomSpan ⟨2687,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2687,by decide⟩ = (⟨1044725417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2687,by decide⟩ = (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2687_0_0j0
  · exact n2687_0_0j1
  · exact n2687_0_0j2
  · exact n2687_0_0j3
  · exact n2687_0_0j4
  · exact n2687_0_0j5
  · exact n2687_0_0j6
  · exact n2687_0_0j7
  · exact n2687_0_0j8
  · exact n2687_0_0j9
  · exact n2687_0_0j10

theorem replayPart83 : CoversIndices AtomReplayed 2656 2688 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2656 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2656
  · intro h
    exact atomReplay2657
  · intro h
    exact atomReplay2658
  · intro h
    exact atomReplay2659
  · intro h
    exact atomReplay2660
  · intro h
    exact atomReplay2661
  · intro h
    exact atomReplay2662
  · intro h
    exact atomReplay2663
  · intro h
    exact atomReplay2664
  · intro h
    exact atomReplay2665
  · intro h
    exact atomReplay2666
  · intro h
    exact atomReplay2667
  · intro h
    exact atomReplay2668
  · intro h
    exact atomReplay2669
  · intro h
    exact atomReplay2670
  · intro h
    exact atomReplay2671
  · intro h
    exact atomReplay2672
  · intro h
    exact atomReplay2673
  · intro h
    exact atomReplay2674
  · intro h
    exact atomReplay2675
  · intro h
    exact atomReplay2676
  · intro h
    exact atomReplay2677
  · intro h
    exact atomReplay2678
  · intro h
    exact atomReplay2679
  · intro h
    exact atomReplay2680
  · intro h
    exact atomReplay2681
  · intro h
    exact atomReplay2682
  · intro h
    exact atomReplay2683
  · intro h
    exact atomReplay2684
  · intro h
    exact atomReplay2685
  · intro h
    exact atomReplay2686
  · intro h
    exact atomReplay2687
end Frankl.CertificateFeature
