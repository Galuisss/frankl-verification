import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part208
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6656_0_0j0 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t0
private theorem n6656_0_0j1 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t1
private theorem n6656_0_0j2 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t2
private theorem n6656_0_0j3 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t3
private theorem n6656_0_0j5 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t5
private theorem n6656_0_0j6 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6656_0_0v (fun _ => activeSpan130) n6656_0_0t6
private theorem n6656_0_0j7 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t7
private theorem n6656_0_0j8 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t8
private theorem n6656_0_0j9 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6656_0_0v (by simp) n6656_0_0t9
private theorem n6656_0_0j4 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6656_valid endpointValue6657_valid endpointPass6656_4
private theorem n6656_0_0j10 : SpanFeatureComponent (atomOwner ⟨6656,by decide⟩) 130 (⟨17152207,26214400,by decide,by decide⟩ : ℚ) (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6656_valid endpointValue6657_valid endpointPass6656_10
theorem atomReplay6656 : Numerics.SpanFeatureBounds (atomOwner ⟨6656,by decide⟩) (atomSpan ⟨6656,by decide⟩) (atomLeft ⟨6656,by decide⟩) (atomRight ⟨6656,by decide⟩) := by
  have hs : atomSpan ⟨6656,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6656,by decide⟩ = (⟨17152207,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6656,by decide⟩ = (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6656_0_0j0
  · exact n6656_0_0j1
  · exact n6656_0_0j2
  · exact n6656_0_0j3
  · exact n6656_0_0j4
  · exact n6656_0_0j5
  · exact n6656_0_0j6
  · exact n6656_0_0j7
  · exact n6656_0_0j8
  · exact n6656_0_0j9
  · exact n6656_0_0j10
private theorem n6657_0_0j0 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t0
private theorem n6657_0_0j1 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t1
private theorem n6657_0_0j2 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t2
private theorem n6657_0_0j3 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t3
private theorem n6657_0_0j5 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t5
private theorem n6657_0_0j6 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6657_0_0v (fun _ => activeSpan130) n6657_0_0t6
private theorem n6657_0_0j7 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t7
private theorem n6657_0_0j8 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t8
private theorem n6657_0_0j9 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6657_0_0v (by simp) n6657_0_0t9
private theorem n6657_0_0j4 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6657_valid endpointValue6658_valid endpointPass6657_4
private theorem n6657_0_0j10 : SpanFeatureComponent (atomOwner ⟨6657,by decide⟩) 130 (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6657_valid endpointValue6658_valid endpointPass6657_10
theorem atomReplay6657 : Numerics.SpanFeatureBounds (atomOwner ⟨6657,by decide⟩) (atomSpan ⟨6657,by decide⟩) (atomLeft ⟨6657,by decide⟩) (atomRight ⟨6657,by decide⟩) := by
  have hs : atomSpan ⟨6657,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6657,by decide⟩ = (⟨29639330603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6657,by decide⟩ = (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6657_0_0j0
  · exact n6657_0_0j1
  · exact n6657_0_0j2
  · exact n6657_0_0j3
  · exact n6657_0_0j4
  · exact n6657_0_0j5
  · exact n6657_0_0j6
  · exact n6657_0_0j7
  · exact n6657_0_0j8
  · exact n6657_0_0j9
  · exact n6657_0_0j10
private theorem n6658_0_0j0 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t0
private theorem n6658_0_0j1 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t1
private theorem n6658_0_0j2 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t2
private theorem n6658_0_0j3 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t3
private theorem n6658_0_0j5 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t5
private theorem n6658_0_0j6 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6658_0_0v (fun _ => activeSpan130) n6658_0_0t6
private theorem n6658_0_0j7 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t7
private theorem n6658_0_0j8 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t8
private theorem n6658_0_0j9 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6658_0_0v (by simp) n6658_0_0t9
private theorem n6658_0_0j4 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6658_valid endpointValue6659_valid endpointPass6658_4
private theorem n6658_0_0j10 : SpanFeatureComponent (atomOwner ⟨6658,by decide⟩) 130 (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6658_valid endpointValue6659_valid endpointPass6658_10
theorem atomReplay6658 : Numerics.SpanFeatureBounds (atomOwner ⟨6658,by decide⟩) (atomSpan ⟨6658,by decide⟩) (atomLeft ⟨6658,by decide⟩) (atomRight ⟨6658,by decide⟩) := by
  have hs : atomSpan ⟨6658,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6658,by decide⟩ = (⟨740991157,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6658,by decide⟩ = (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6658_0_0j0
  · exact n6658_0_0j1
  · exact n6658_0_0j2
  · exact n6658_0_0j3
  · exact n6658_0_0j4
  · exact n6658_0_0j5
  · exact n6658_0_0j6
  · exact n6658_0_0j7
  · exact n6658_0_0j8
  · exact n6658_0_0j9
  · exact n6658_0_0j10
private theorem n6659_0_0j0 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t0
private theorem n6659_0_0j1 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t1
private theorem n6659_0_0j2 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t2
private theorem n6659_0_0j3 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t3
private theorem n6659_0_0j5 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t5
private theorem n6659_0_0j6 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6659_0_0v (fun _ => activeSpan130) n6659_0_0t6
private theorem n6659_0_0j7 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t7
private theorem n6659_0_0j8 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t8
private theorem n6659_0_0j9 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6659_0_0v (by simp) n6659_0_0t9
private theorem n6659_0_0j4 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6659_valid endpointValue6660_valid endpointPass6659_4
private theorem n6659_0_0j10 : SpanFeatureComponent (atomOwner ⟨6659,by decide⟩) 130 (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) (⟨1447279,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6659_valid endpointValue6660_valid endpointPass6659_10
theorem atomReplay6659 : Numerics.SpanFeatureBounds (atomOwner ⟨6659,by decide⟩) (atomSpan ⟨6659,by decide⟩) (atomLeft ⟨6659,by decide⟩) (atomRight ⟨6659,by decide⟩) := by
  have hs : atomSpan ⟨6659,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6659,by decide⟩ = (⟨1097776323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6659,by decide⟩ = (⟨1447279,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6659_0_0j0
  · exact n6659_0_0j1
  · exact n6659_0_0j2
  · exact n6659_0_0j3
  · exact n6659_0_0j4
  · exact n6659_0_0j5
  · exact n6659_0_0j6
  · exact n6659_0_0j7
  · exact n6659_0_0j8
  · exact n6659_0_0j9
  · exact n6659_0_0j10
private theorem n6660_0_0j0 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t0
private theorem n6660_0_0j1 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t1
private theorem n6660_0_0j2 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t2
private theorem n6660_0_0j3 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t3
private theorem n6660_0_0j5 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t5
private theorem n6660_0_0j6 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6660_0_0v (fun _ => activeSpan130) n6660_0_0t6
private theorem n6660_0_0j7 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t7
private theorem n6660_0_0j8 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t8
private theorem n6660_0_0j9 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6660_0_0v (by simp) n6660_0_0t9
private theorem n6660_0_0j4 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6660_valid endpointValue6661_valid endpointPass6660_4
private theorem n6660_0_0j10 : SpanFeatureComponent (atomOwner ⟨6660,by decide⟩) 130 (⟨1447279,2211840,by decide,by decide⟩ : ℚ) (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6660_valid endpointValue6661_valid endpointPass6660_10
theorem atomReplay6660 : Numerics.SpanFeatureBounds (atomOwner ⟨6660,by decide⟩) (atomSpan ⟨6660,by decide⟩) (atomLeft ⟨6660,by decide⟩) (atomRight ⟨6660,by decide⟩) := by
  have hs : atomSpan ⟨6660,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6660,by decide⟩ = (⟨1447279,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6660,by decide⟩ = (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6660_0_0j0
  · exact n6660_0_0j1
  · exact n6660_0_0j2
  · exact n6660_0_0j3
  · exact n6660_0_0j4
  · exact n6660_0_0j5
  · exact n6660_0_0j6
  · exact n6660_0_0j7
  · exact n6660_0_0j8
  · exact n6660_0_0j9
  · exact n6660_0_0j10
private theorem n6661_0_0j0 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t0
private theorem n6661_0_0j1 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t1
private theorem n6661_0_0j2 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t2
private theorem n6661_0_0j3 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t3
private theorem n6661_0_0j5 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t5
private theorem n6661_0_0j6 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6661_0_0v (fun _ => activeSpan130) n6661_0_0t6
private theorem n6661_0_0j7 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t7
private theorem n6661_0_0j8 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t8
private theorem n6661_0_0j9 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6661_0_0v (by simp) n6661_0_0t9
private theorem n6661_0_0j4 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6661_valid endpointValue6662_valid endpointPass6661_4
private theorem n6661_0_0j10 : SpanFeatureComponent (atomOwner ⟨6661,by decide⟩) 130 (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) (⟨137226373,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6661_valid endpointValue6662_valid endpointPass6661_10
theorem atomReplay6661 : Numerics.SpanFeatureBounds (atomOwner ⟨6661,by decide⟩) (atomSpan ⟨6661,by decide⟩) (atomLeft ⟨6661,by decide⟩) (atomRight ⟨6661,by decide⟩) := by
  have hs : atomSpan ⟨6661,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6661,by decide⟩ = (⟨29640585871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6661,by decide⟩ = (⟨137226373,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6661_0_0j0
  · exact n6661_0_0j1
  · exact n6661_0_0j2
  · exact n6661_0_0j3
  · exact n6661_0_0j4
  · exact n6661_0_0j5
  · exact n6661_0_0j6
  · exact n6661_0_0j7
  · exact n6661_0_0j8
  · exact n6661_0_0j9
  · exact n6661_0_0j10
private theorem n6662_0_0j0 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t0
private theorem n6662_0_0j1 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t1
private theorem n6662_0_0j2 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t2
private theorem n6662_0_0j3 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t3
private theorem n6662_0_0j5 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t5
private theorem n6662_0_0j6 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6662_0_0v (fun _ => activeSpan130) n6662_0_0t6
private theorem n6662_0_0j7 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t7
private theorem n6662_0_0j8 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t8
private theorem n6662_0_0j9 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6662_0_0v (by simp) n6662_0_0t9
private theorem n6662_0_0j4 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6662_valid endpointValue6663_valid endpointPass6662_4
private theorem n6662_0_0j10 : SpanFeatureComponent (atomOwner ⟨6662,by decide⟩) 130 (⟨137226373,209715200,by decide,by decide⟩ : ℚ) (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6662_valid endpointValue6663_valid endpointPass6662_10
theorem atomReplay6662 : Numerics.SpanFeatureBounds (atomOwner ⟨6662,by decide⟩) (atomSpan ⟨6662,by decide⟩) (atomLeft ⟨6662,by decide⟩) (atomRight ⟨6662,by decide⟩) := by
  have hs : atomSpan ⟨6662,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6662,by decide⟩ = (⟨137226373,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6662,by decide⟩ = (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6662_0_0j0
  · exact n6662_0_0j1
  · exact n6662_0_0j2
  · exact n6662_0_0j3
  · exact n6662_0_0j4
  · exact n6662_0_0j5
  · exact n6662_0_0j6
  · exact n6662_0_0j7
  · exact n6662_0_0j8
  · exact n6662_0_0j9
  · exact n6662_0_0j10
private theorem n6663_0_0j0 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t0
private theorem n6663_0_0j1 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t1
private theorem n6663_0_0j2 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t2
private theorem n6663_0_0j3 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t3
private theorem n6663_0_0j5 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t5
private theorem n6663_0_0j6 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6663_0_0v (fun _ => activeSpan130) n6663_0_0t6
private theorem n6663_0_0j7 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t7
private theorem n6663_0_0j8 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t8
private theorem n6663_0_0j9 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6663_0_0v (by simp) n6663_0_0t9
private theorem n6663_0_0j4 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6663_valid endpointValue6664_valid endpointPass6663_4
private theorem n6663_0_0j10 : SpanFeatureComponent (atomOwner ⟨6663,by decide⟩) 130 (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) (⟨463148659,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6663_valid endpointValue6664_valid endpointPass6663_10
theorem atomReplay6663 : Numerics.SpanFeatureBounds (atomOwner ⟨6663,by decide⟩) (atomSpan ⟨6663,by decide⟩) (atomLeft ⟨6663,by decide⟩) (atomRight ⟨6663,by decide⟩) := by
  have hs : atomSpan ⟨6663,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6663,by decide⟩ = (⟨5928241201,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6663,by decide⟩ = (⟨463148659,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6663_0_0j0
  · exact n6663_0_0j1
  · exact n6663_0_0j2
  · exact n6663_0_0j3
  · exact n6663_0_0j4
  · exact n6663_0_0j5
  · exact n6663_0_0j6
  · exact n6663_0_0j7
  · exact n6663_0_0j8
  · exact n6663_0_0j9
  · exact n6663_0_0j10
private theorem n6664_0_0j0 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t0
private theorem n6664_0_0j1 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t1
private theorem n6664_0_0j2 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t2
private theorem n6664_0_0j3 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t3
private theorem n6664_0_0j5 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t5
private theorem n6664_0_0j6 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6664_0_0v (fun _ => activeSpan130) n6664_0_0t6
private theorem n6664_0_0j7 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t7
private theorem n6664_0_0j8 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t8
private theorem n6664_0_0j9 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6664_0_0v (by simp) n6664_0_0t9
private theorem n6664_0_0j4 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6664_valid endpointValue6665_valid endpointPass6664_4
private theorem n6664_0_0j10 : SpanFeatureComponent (atomOwner ⟨6664,by decide⟩) 130 (⟨463148659,707788800,by decide,by decide⟩ : ℚ) (⟨43913809,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6664_valid endpointValue6665_valid endpointPass6664_10
theorem atomReplay6664 : Numerics.SpanFeatureBounds (atomOwner ⟨6664,by decide⟩) (atomSpan ⟨6664,by decide⟩) (atomLeft ⟨6664,by decide⟩) (atomRight ⟨6664,by decide⟩) := by
  have hs : atomSpan ⟨6664,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6664,by decide⟩ = (⟨463148659,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6664,by decide⟩ = (⟨43913809,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6664_0_0j0
  · exact n6664_0_0j1
  · exact n6664_0_0j2
  · exact n6664_0_0j3
  · exact n6664_0_0j4
  · exact n6664_0_0j5
  · exact n6664_0_0j6
  · exact n6664_0_0j7
  · exact n6664_0_0j8
  · exact n6664_0_0j9
  · exact n6664_0_0j10
private theorem n6665_0_0j0 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t0
private theorem n6665_0_0j1 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t1
private theorem n6665_0_0j2 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t2
private theorem n6665_0_0j3 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t3
private theorem n6665_0_0j5 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t5
private theorem n6665_0_0j6 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6665_0_0v (fun _ => activeSpan130) n6665_0_0t6
private theorem n6665_0_0j7 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t7
private theorem n6665_0_0j8 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t8
private theorem n6665_0_0j9 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6665_0_0v (by simp) n6665_0_0t9
private theorem n6665_0_0j4 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6665_valid endpointValue6666_valid endpointPass6665_4
private theorem n6665_0_0j10 : SpanFeatureComponent (atomOwner ⟨6665,by decide⟩) 130 (⟨43913809,67108864,by decide,by decide⟩ : ℚ) (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6665_valid endpointValue6666_valid endpointPass6665_10
theorem atomReplay6665 : Numerics.SpanFeatureBounds (atomOwner ⟨6665,by decide⟩) (atomSpan ⟨6665,by decide⟩) (atomLeft ⟨6665,by decide⟩) (atomRight ⟨6665,by decide⟩) := by
  have hs : atomSpan ⟨6665,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6665,by decide⟩ = (⟨43913809,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6665,by decide⟩ = (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6665_0_0j0
  · exact n6665_0_0j1
  · exact n6665_0_0j2
  · exact n6665_0_0j3
  · exact n6665_0_0j4
  · exact n6665_0_0j5
  · exact n6665_0_0j6
  · exact n6665_0_0j7
  · exact n6665_0_0j8
  · exact n6665_0_0j9
  · exact n6665_0_0j10
private theorem n6666_0_0j0 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t0
private theorem n6666_0_0j1 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t1
private theorem n6666_0_0j2 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t2
private theorem n6666_0_0j3 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t3
private theorem n6666_0_0j5 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t5
private theorem n6666_0_0j6 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6666_0_0v (fun _ => activeSpan130) n6666_0_0t6
private theorem n6666_0_0j7 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t7
private theorem n6666_0_0j8 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t8
private theorem n6666_0_0j9 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6666_0_0v (by simp) n6666_0_0t9
private theorem n6666_0_0j4 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6666_valid endpointValue6667_valid endpointPass6666_4
private theorem n6666_0_0j10 : SpanFeatureComponent (atomOwner ⟨6666,by decide⟩) 130 (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6666_valid endpointValue6667_valid endpointPass6666_10
theorem atomReplay6666 : Numerics.SpanFeatureBounds (atomOwner ⟨6666,by decide⟩) (atomSpan ⟨6666,by decide⟩) (atomLeft ⟨6666,by decide⟩) (atomRight ⟨6666,by decide⟩) := by
  have hs : atomSpan ⟨6666,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6666,by decide⟩ = (⟨3705265837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6666,by decide⟩ = (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6666_0_0j0
  · exact n6666_0_0j1
  · exact n6666_0_0j2
  · exact n6666_0_0j3
  · exact n6666_0_0j4
  · exact n6666_0_0j5
  · exact n6666_0_0j6
  · exact n6666_0_0j7
  · exact n6666_0_0j8
  · exact n6666_0_0j9
  · exact n6666_0_0j10
private theorem n6667_0_0j0 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t0
private theorem n6667_0_0j1 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t1
private theorem n6667_0_0j2 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t2
private theorem n6667_0_0j3 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t3
private theorem n6667_0_0j5 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t5
private theorem n6667_0_0j6 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6667_0_0v (fun _ => activeSpan130) n6667_0_0t6
private theorem n6667_0_0j7 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t7
private theorem n6667_0_0j8 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t8
private theorem n6667_0_0j9 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6667_0_0v (by simp) n6667_0_0t9
private theorem n6667_0_0j4 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6667_valid endpointValue6668_valid endpointPass6667_4
private theorem n6667_0_0j10 : SpanFeatureComponent (atomOwner ⟨6667,by decide⟩) 130 (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) (⟨428859,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6667_valid endpointValue6668_valid endpointPass6667_10
theorem atomReplay6667 : Numerics.SpanFeatureBounds (atomOwner ⟨6667,by decide⟩) (atomSpan ⟨6667,by decide⟩) (atomLeft ⟨6667,by decide⟩) (atomRight ⟨6667,by decide⟩) := by
  have hs : atomSpan ⟨6667,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6667,by decide⟩ = (⟨29642431033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6667,by decide⟩ = (⟨428859,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6667_0_0j0
  · exact n6667_0_0j1
  · exact n6667_0_0j2
  · exact n6667_0_0j3
  · exact n6667_0_0j4
  · exact n6667_0_0j5
  · exact n6667_0_0j6
  · exact n6667_0_0j7
  · exact n6667_0_0j8
  · exact n6667_0_0j9
  · exact n6667_0_0j10
private theorem n6668_0_0j0 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t0
private theorem n6668_0_0j1 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t1
private theorem n6668_0_0j2 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t2
private theorem n6668_0_0j3 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t3
private theorem n6668_0_0j5 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t5
private theorem n6668_0_0j6 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6668_0_0v (fun _ => activeSpan130) n6668_0_0t6
private theorem n6668_0_0j7 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t7
private theorem n6668_0_0j8 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t8
private theorem n6668_0_0j9 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6668_0_0v (by simp) n6668_0_0t9
private theorem n6668_0_0j4 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6668_valid endpointValue6669_valid endpointPass6668_4
private theorem n6668_0_0j10 : SpanFeatureComponent (atomOwner ⟨6668,by decide⟩) 130 (⟨428859,655360,by decide,by decide⟩ : ℚ) (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6668_valid endpointValue6669_valid endpointPass6668_10
theorem atomReplay6668 : Numerics.SpanFeatureBounds (atomOwner ⟨6668,by decide⟩) (atomSpan ⟨6668,by decide⟩) (atomLeft ⟨6668,by decide⟩) (atomRight ⟨6668,by decide⟩) := by
  have hs : atomSpan ⟨6668,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6668,by decide⟩ = (⟨428859,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6668,by decide⟩ = (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6668_0_0j0
  · exact n6668_0_0j1
  · exact n6668_0_0j2
  · exact n6668_0_0j3
  · exact n6668_0_0j4
  · exact n6668_0_0j5
  · exact n6668_0_0j6
  · exact n6668_0_0j7
  · exact n6668_0_0j8
  · exact n6668_0_0j9
  · exact n6668_0_0j10
private theorem n6669_0_0j0 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t0
private theorem n6669_0_0j1 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t1
private theorem n6669_0_0j2 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t2
private theorem n6669_0_0j3 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t3
private theorem n6669_0_0j5 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t5
private theorem n6669_0_0j6 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6669_0_0v (fun _ => activeSpan130) n6669_0_0t6
private theorem n6669_0_0j7 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t7
private theorem n6669_0_0j8 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t8
private theorem n6669_0_0j9 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6669_0_0v (by simp) n6669_0_0t9
private theorem n6669_0_0j4 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6669_valid endpointValue6670_valid endpointPass6669_4
private theorem n6669_0_0j10 : SpanFeatureComponent (atomOwner ⟨6669,by decide⟩) 130 (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6669_valid endpointValue6670_valid endpointPass6669_10
theorem atomReplay6669 : Numerics.SpanFeatureBounds (atomOwner ⟨6669,by decide⟩) (atomSpan ⟨6669,by decide⟩) (atomLeft ⟨6669,by decide⟩) (atomRight ⟨6669,by decide⟩) := by
  have hs : atomSpan ⟨6669,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6669,by decide⟩ = (⟨29643035831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6669,by decide⟩ = (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6669_0_0j0
  · exact n6669_0_0j1
  · exact n6669_0_0j2
  · exact n6669_0_0j3
  · exact n6669_0_0j4
  · exact n6669_0_0j5
  · exact n6669_0_0j6
  · exact n6669_0_0j7
  · exact n6669_0_0j8
  · exact n6669_0_0j9
  · exact n6669_0_0j10
private theorem n6670_0_0j0 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t0
private theorem n6670_0_0j1 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t1
private theorem n6670_0_0j2 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t2
private theorem n6670_0_0j3 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t3
private theorem n6670_0_0j5 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t5
private theorem n6670_0_0j6 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6670_0_0v (fun _ => activeSpan130) n6670_0_0t6
private theorem n6670_0_0j7 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t7
private theorem n6670_0_0j8 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t8
private theorem n6670_0_0j9 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6670_0_0v (by simp) n6670_0_0t9
private theorem n6670_0_0j4 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6670_valid endpointValue6671_valid endpointPass6670_4
private theorem n6670_0_0j10 : SpanFeatureComponent (atomOwner ⟨6670,by decide⟩) 130 (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6670_valid endpointValue6671_valid endpointPass6670_10
theorem atomReplay6670 : Numerics.SpanFeatureBounds (atomOwner ⟨6670,by decide⟩) (atomSpan ⟨6670,by decide⟩) (atomLeft ⟨6670,by decide⟩) (atomRight ⟨6670,by decide⟩) := by
  have hs : atomSpan ⟨6670,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6670,by decide⟩ = (⟨741083407,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6670,by decide⟩ = (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6670_0_0j0
  · exact n6670_0_0j1
  · exact n6670_0_0j2
  · exact n6670_0_0j3
  · exact n6670_0_0j4
  · exact n6670_0_0j5
  · exact n6670_0_0j6
  · exact n6670_0_0j7
  · exact n6670_0_0j8
  · exact n6670_0_0j9
  · exact n6670_0_0j10
private theorem n6671_0_0j0 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t0
private theorem n6671_0_0j1 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t1
private theorem n6671_0_0j2 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t2
private theorem n6671_0_0j3 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t3
private theorem n6671_0_0j5 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t5
private theorem n6671_0_0j6 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6671_0_0v (fun _ => activeSpan130) n6671_0_0t6
private theorem n6671_0_0j7 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t7
private theorem n6671_0_0j8 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t8
private theorem n6671_0_0j9 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6671_0_0v (by simp) n6671_0_0t9
private theorem n6671_0_0j4 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6671_valid endpointValue6672_valid endpointPass6671_4
private theorem n6671_0_0j10 : SpanFeatureComponent (atomOwner ⟨6671,by decide⟩) 130 (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) (⟨463186457,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6671_valid endpointValue6672_valid endpointPass6671_10
theorem atomReplay6671 : Numerics.SpanFeatureBounds (atomOwner ⟨6671,by decide⟩) (atomSpan ⟨6671,by decide⟩) (atomLeft ⟨6671,by decide⟩) (atomRight ⟨6671,by decide⟩) := by
  have hs : atomSpan ⟨6671,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6671,by decide⟩ = (⟨1097912423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6671,by decide⟩ = (⟨463186457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6671_0_0j0
  · exact n6671_0_0j1
  · exact n6671_0_0j2
  · exact n6671_0_0j3
  · exact n6671_0_0j4
  · exact n6671_0_0j5
  · exact n6671_0_0j6
  · exact n6671_0_0j7
  · exact n6671_0_0j8
  · exact n6671_0_0j9
  · exact n6671_0_0j10
private theorem n6672_0_0j0 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t0
private theorem n6672_0_0j1 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t1
private theorem n6672_0_0j2 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t2
private theorem n6672_0_0j3 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t3
private theorem n6672_0_0j5 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t5
private theorem n6672_0_0j6 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6672_0_0v (fun _ => activeSpan130) n6672_0_0t6
private theorem n6672_0_0j7 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t7
private theorem n6672_0_0j8 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t8
private theorem n6672_0_0j9 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6672_0_0v (by simp) n6672_0_0t9
private theorem n6672_0_0j4 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6672_valid endpointValue6673_valid endpointPass6672_4
private theorem n6672_0_0j10 : SpanFeatureComponent (atomOwner ⟨6672,by decide⟩) 130 (⟨463186457,707788800,by decide,by decide⟩ : ℚ) (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6672_valid endpointValue6673_valid endpointPass6672_10
theorem atomReplay6672 : Numerics.SpanFeatureBounds (atomOwner ⟨6672,by decide⟩) (atomSpan ⟨6672,by decide⟩) (atomLeft ⟨6672,by decide⟩) (atomRight ⟨6672,by decide⟩) := by
  have hs : atomSpan ⟨6672,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6672,by decide⟩ = (⟨463186457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6672,by decide⟩ = (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6672_0_0j0
  · exact n6672_0_0j1
  · exact n6672_0_0j2
  · exact n6672_0_0j3
  · exact n6672_0_0j4
  · exact n6672_0_0j5
  · exact n6672_0_0j6
  · exact n6672_0_0j7
  · exact n6672_0_0j8
  · exact n6672_0_0j9
  · exact n6672_0_0j10
private theorem n6673_0_0j0 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t0
private theorem n6673_0_0j1 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t1
private theorem n6673_0_0j2 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t2
private theorem n6673_0_0j3 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t3
private theorem n6673_0_0j5 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t5
private theorem n6673_0_0j6 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6673_0_0v (fun _ => activeSpan130) n6673_0_0t6
private theorem n6673_0_0j7 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t7
private theorem n6673_0_0j8 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t8
private theorem n6673_0_0j9 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6673_0_0v (by simp) n6673_0_0t9
private theorem n6673_0_0j4 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6673_valid endpointValue6674_valid endpointPass6673_4
private theorem n6673_0_0j10 : SpanFeatureComponent (atomOwner ⟨6673,by decide⟩) 130 (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) (⟨137243171,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6673_valid endpointValue6674_valid endpointPass6673_10
theorem atomReplay6673 : Numerics.SpanFeatureBounds (atomOwner ⟨6673,by decide⟩) (atomSpan ⟨6673,by decide⟩) (atomLeft ⟨6673,by decide⟩) (atomRight ⟨6673,by decide⟩) := by
  have hs : atomSpan ⟨6673,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6673,by decide⟩ = (⟨5928845951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6673,by decide⟩ = (⟨137243171,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6673_0_0j0
  · exact n6673_0_0j1
  · exact n6673_0_0j2
  · exact n6673_0_0j3
  · exact n6673_0_0j4
  · exact n6673_0_0j5
  · exact n6673_0_0j6
  · exact n6673_0_0j7
  · exact n6673_0_0j8
  · exact n6673_0_0j9
  · exact n6673_0_0j10
private theorem n6674_0_0j0 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t0
private theorem n6674_0_0j1 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t1
private theorem n6674_0_0j2 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t2
private theorem n6674_0_0j3 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t3
private theorem n6674_0_0j5 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t5
private theorem n6674_0_0j6 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6674_0_0v (fun _ => activeSpan130) n6674_0_0t6
private theorem n6674_0_0j7 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t7
private theorem n6674_0_0j8 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t8
private theorem n6674_0_0j9 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6674_0_0v (by simp) n6674_0_0t9
private theorem n6674_0_0j4 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6674_valid endpointValue6675_valid endpointPass6674_4
private theorem n6674_0_0j10 : SpanFeatureComponent (atomOwner ⟨6674,by decide⟩) 130 (⟨137243171,209715200,by decide,by decide⟩ : ℚ) (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6674_valid endpointValue6675_valid endpointPass6674_10
theorem atomReplay6674 : Numerics.SpanFeatureBounds (atomOwner ⟨6674,by decide⟩) (atomSpan ⟨6674,by decide⟩) (atomLeft ⟨6674,by decide⟩) (atomRight ⟨6674,by decide⟩) := by
  have hs : atomSpan ⟨6674,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6674,by decide⟩ = (⟨137243171,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6674,by decide⟩ = (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6674_0_0j0
  · exact n6674_0_0j1
  · exact n6674_0_0j2
  · exact n6674_0_0j3
  · exact n6674_0_0j4
  · exact n6674_0_0j5
  · exact n6674_0_0j6
  · exact n6674_0_0j7
  · exact n6674_0_0j8
  · exact n6674_0_0j9
  · exact n6674_0_0j10
private theorem n6675_0_0j0 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t0
private theorem n6675_0_0j1 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t1
private theorem n6675_0_0j2 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t2
private theorem n6675_0_0j3 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t3
private theorem n6675_0_0j5 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t5
private theorem n6675_0_0j6 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6675_0_0v (fun _ => activeSpan130) n6675_0_0t6
private theorem n6675_0_0j7 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t7
private theorem n6675_0_0j8 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t8
private theorem n6675_0_0j9 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6675_0_0v (by simp) n6675_0_0t9
private theorem n6675_0_0j4 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6675_valid endpointValue6676_valid endpointPass6675_4
private theorem n6675_0_0j10 : SpanFeatureComponent (atomOwner ⟨6675,by decide⟩) 130 (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) (⟨904697,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6675_valid endpointValue6676_valid endpointPass6675_10
theorem atomReplay6675 : Numerics.SpanFeatureBounds (atomOwner ⟨6675,by decide⟩) (atomSpan ⟨6675,by decide⟩) (atomLeft ⟨6675,by decide⟩) (atomRight ⟨6675,by decide⟩) := by
  have hs : atomSpan ⟨6675,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6675,by decide⟩ = (⟨5928963757,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6675,by decide⟩ = (⟨904697,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6675_0_0j0
  · exact n6675_0_0j1
  · exact n6675_0_0j2
  · exact n6675_0_0j3
  · exact n6675_0_0j4
  · exact n6675_0_0j5
  · exact n6675_0_0j6
  · exact n6675_0_0j7
  · exact n6675_0_0j8
  · exact n6675_0_0j9
  · exact n6675_0_0j10
private theorem n6676_0_0j0 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t0
private theorem n6676_0_0j1 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t1
private theorem n6676_0_0j2 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t2
private theorem n6676_0_0j3 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t3
private theorem n6676_0_0j5 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t5
private theorem n6676_0_0j6 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6676_0_0v (fun _ => activeSpan130) n6676_0_0t6
private theorem n6676_0_0j7 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t7
private theorem n6676_0_0j8 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t8
private theorem n6676_0_0j9 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6676_0_0v (by simp) n6676_0_0t9
private theorem n6676_0_0j4 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6676_valid endpointValue6677_valid endpointPass6676_4
private theorem n6676_0_0j10 : SpanFeatureComponent (atomOwner ⟨6676,by decide⟩) 130 (⟨904697,1382400,by decide,by decide⟩ : ℚ) (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6676_valid endpointValue6677_valid endpointPass6676_10
theorem atomReplay6676 : Numerics.SpanFeatureBounds (atomOwner ⟨6676,by decide⟩) (atomSpan ⟨6676,by decide⟩) (atomLeft ⟨6676,by decide⟩) (atomRight ⟨6676,by decide⟩) := by
  have hs : atomSpan ⟨6676,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6676,by decide⟩ = (⟨904697,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6676,by decide⟩ = (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6676_0_0j0
  · exact n6676_0_0j1
  · exact n6676_0_0j2
  · exact n6676_0_0j3
  · exact n6676_0_0j4
  · exact n6676_0_0j5
  · exact n6676_0_0j6
  · exact n6676_0_0j7
  · exact n6676_0_0j8
  · exact n6676_0_0j9
  · exact n6676_0_0j10
private theorem n6677_0_0j0 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t0
private theorem n6677_0_0j1 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t1
private theorem n6677_0_0j2 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t2
private theorem n6677_0_0j3 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t3
private theorem n6677_0_0j5 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t5
private theorem n6677_0_0j6 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6677_0_0v (fun _ => activeSpan130) n6677_0_0t6
private theorem n6677_0_0j7 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t7
private theorem n6677_0_0j8 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t8
private theorem n6677_0_0j9 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6677_0_0v (by simp) n6677_0_0t9
private theorem n6677_0_0j4 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6677_valid endpointValue6678_valid endpointPass6677_4
private theorem n6677_0_0j10 : SpanFeatureComponent (atomOwner ⟨6677,by decide⟩) 130 (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6677_valid endpointValue6678_valid endpointPass6677_10
theorem atomReplay6677 : Numerics.SpanFeatureBounds (atomOwner ⟨6677,by decide⟩) (atomSpan ⟨6677,by decide⟩) (atomLeft ⟨6677,by decide⟩) (atomRight ⟨6677,by decide⟩) := by
  have hs : atomSpan ⟨6677,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6677,by decide⟩ = (⟨1097977869,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6677,by decide⟩ = (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6677_0_0j0
  · exact n6677_0_0j1
  · exact n6677_0_0j2
  · exact n6677_0_0j3
  · exact n6677_0_0j4
  · exact n6677_0_0j5
  · exact n6677_0_0j6
  · exact n6677_0_0j7
  · exact n6677_0_0j8
  · exact n6677_0_0j9
  · exact n6677_0_0j10
private theorem n6678_0_0j0 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t0
private theorem n6678_0_0j1 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t1
private theorem n6678_0_0j2 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t2
private theorem n6678_0_0j3 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t3
private theorem n6678_0_0j5 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t5
private theorem n6678_0_0j6 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6678_0_0v (fun _ => activeSpan130) n6678_0_0t6
private theorem n6678_0_0j7 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t7
private theorem n6678_0_0j8 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t8
private theorem n6678_0_0j9 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6678_0_0v (by simp) n6678_0_0t9
private theorem n6678_0_0j4 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6678_valid endpointValue6679_valid endpointPass6678_4
private theorem n6678_0_0j10 : SpanFeatureComponent (atomOwner ⟨6678,by decide⟩) 130 (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6678_valid endpointValue6679_valid endpointPass6678_10
theorem atomReplay6678 : Numerics.SpanFeatureBounds (atomOwner ⟨6678,by decide⟩) (atomSpan ⟨6678,by decide⟩) (atomLeft ⟨6678,by decide⟩) (atomRight ⟨6678,by decide⟩) := by
  have hs : atomSpan ⟨6678,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6678,by decide⟩ = (⟨741142307,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6678,by decide⟩ = (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6678_0_0j0
  · exact n6678_0_0j1
  · exact n6678_0_0j2
  · exact n6678_0_0j3
  · exact n6678_0_0j4
  · exact n6678_0_0j5
  · exact n6678_0_0j6
  · exact n6678_0_0j7
  · exact n6678_0_0j8
  · exact n6678_0_0j9
  · exact n6678_0_0j10
private theorem n6679_0_0j0 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t0
private theorem n6679_0_0j1 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t1
private theorem n6679_0_0j2 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t2
private theorem n6679_0_0j3 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t3
private theorem n6679_0_0j5 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t5
private theorem n6679_0_0j6 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6679_0_0v (fun _ => activeSpan130) n6679_0_0t6
private theorem n6679_0_0j7 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t7
private theorem n6679_0_0j8 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t8
private theorem n6679_0_0j9 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6679_0_0v (by simp) n6679_0_0t9
private theorem n6679_0_0j4 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6679_valid endpointValue6680_valid endpointPass6679_4
private theorem n6679_0_0j10 : SpanFeatureComponent (atomOwner ⟨6679,by decide⟩) 130 (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) (⟨3431281,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6679_valid endpointValue6680_valid endpointPass6679_10
theorem atomReplay6679 : Numerics.SpanFeatureBounds (atomOwner ⟨6679,by decide⟩) (atomSpan ⟨6679,by decide⟩) (atomLeft ⟨6679,by decide⟩) (atomRight ⟨6679,by decide⟩) := by
  have hs : atomSpan ⟨6679,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6679,by decide⟩ = (⟨29645980741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6679,by decide⟩ = (⟨3431281,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6679_0_0j0
  · exact n6679_0_0j1
  · exact n6679_0_0j2
  · exact n6679_0_0j3
  · exact n6679_0_0j4
  · exact n6679_0_0j5
  · exact n6679_0_0j6
  · exact n6679_0_0j7
  · exact n6679_0_0j8
  · exact n6679_0_0j9
  · exact n6679_0_0j10
private theorem n6680_0_0j0 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t0
private theorem n6680_0_0j1 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t1
private theorem n6680_0_0j2 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t2
private theorem n6680_0_0j3 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t3
private theorem n6680_0_0j5 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t5
private theorem n6680_0_0j6 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6680_0_0v (fun _ => activeSpan130) n6680_0_0t6
private theorem n6680_0_0j7 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t7
private theorem n6680_0_0j8 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t8
private theorem n6680_0_0j9 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6680_0_0v (by simp) n6680_0_0t9
private theorem n6680_0_0j4 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6680_valid endpointValue6681_valid endpointPass6680_4
private theorem n6680_0_0j10 : SpanFeatureComponent (atomOwner ⟨6680,by decide⟩) 130 (⟨3431281,5242880,by decide,by decide⟩ : ℚ) (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6680_valid endpointValue6681_valid endpointPass6680_10
theorem atomReplay6680 : Numerics.SpanFeatureBounds (atomOwner ⟨6680,by decide⟩) (atomSpan ⟨6680,by decide⟩) (atomLeft ⟨6680,by decide⟩) (atomRight ⟨6680,by decide⟩) := by
  have hs : atomSpan ⟨6680,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6680,by decide⟩ = (⟨3431281,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6680,by decide⟩ = (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6680_0_0j0
  · exact n6680_0_0j1
  · exact n6680_0_0j2
  · exact n6680_0_0j3
  · exact n6680_0_0j4
  · exact n6680_0_0j5
  · exact n6680_0_0j6
  · exact n6680_0_0j7
  · exact n6680_0_0j8
  · exact n6680_0_0j9
  · exact n6680_0_0j10
private theorem n6681_0_0j0 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t0
private theorem n6681_0_0j1 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t1
private theorem n6681_0_0j2 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t2
private theorem n6681_0_0j3 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t3
private theorem n6681_0_0j5 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t5
private theorem n6681_0_0j6 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6681_0_0v (fun _ => activeSpan130) n6681_0_0t6
private theorem n6681_0_0j7 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t7
private theorem n6681_0_0j8 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t8
private theorem n6681_0_0j9 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6681_0_0v (by simp) n6681_0_0t9
private theorem n6681_0_0j4 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6681_valid endpointValue6682_valid endpointPass6681_4
private theorem n6681_0_0j10 : SpanFeatureComponent (atomOwner ⟨6681,by decide⟩) 130 (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6681_valid endpointValue6682_valid endpointPass6681_10
theorem atomReplay6681 : Numerics.SpanFeatureBounds (atomOwner ⟨6681,by decide⟩) (atomSpan ⟨6681,by decide⟩) (atomLeft ⟨6681,by decide⟩) (atomRight ⟨6681,by decide⟩) := by
  have hs : atomSpan ⟨6681,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6681,by decide⟩ = (⟨29646553571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6681,by decide⟩ = (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6681_0_0j0
  · exact n6681_0_0j1
  · exact n6681_0_0j2
  · exact n6681_0_0j3
  · exact n6681_0_0j4
  · exact n6681_0_0j5
  · exact n6681_0_0j6
  · exact n6681_0_0j7
  · exact n6681_0_0j8
  · exact n6681_0_0j9
  · exact n6681_0_0j10
private theorem n6682_0_0j0 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t0
private theorem n6682_0_0j1 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t1
private theorem n6682_0_0j2 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t2
private theorem n6682_0_0j3 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t3
private theorem n6682_0_0j5 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t5
private theorem n6682_0_0j6 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6682_0_0v (fun _ => activeSpan130) n6682_0_0t6
private theorem n6682_0_0j7 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t7
private theorem n6682_0_0j8 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t8
private theorem n6682_0_0j9 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6682_0_0v (by simp) n6682_0_0t9
private theorem n6682_0_0j4 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6682_valid endpointValue6683_valid endpointPass6682_4
private theorem n6682_0_0j10 : SpanFeatureComponent (atomOwner ⟨6682,by decide⟩) 130 (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) (⟨219608303,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6682_valid endpointValue6683_valid endpointPass6682_10
theorem atomReplay6682 : Numerics.SpanFeatureBounds (atomOwner ⟨6682,by decide⟩) (atomSpan ⟨6682,by decide⟩) (atomLeft ⟨6682,by decide⟩) (atomRight ⟨6682,by decide⟩) := by
  have hs : atomSpan ⟨6682,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6682,by decide⟩ = (⟨3705854741,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6682,by decide⟩ = (⟨219608303,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6682_0_0j0
  · exact n6682_0_0j1
  · exact n6682_0_0j2
  · exact n6682_0_0j3
  · exact n6682_0_0j4
  · exact n6682_0_0j5
  · exact n6682_0_0j6
  · exact n6682_0_0j7
  · exact n6682_0_0j8
  · exact n6682_0_0j9
  · exact n6682_0_0j10
private theorem n6683_0_0j0 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t0
private theorem n6683_0_0j1 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t1
private theorem n6683_0_0j2 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t2
private theorem n6683_0_0j3 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t3
private theorem n6683_0_0j5 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t5
private theorem n6683_0_0j6 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6683_0_0v (fun _ => activeSpan130) n6683_0_0t6
private theorem n6683_0_0j7 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t7
private theorem n6683_0_0j8 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t8
private theorem n6683_0_0j9 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6683_0_0v (by simp) n6683_0_0t9
private theorem n6683_0_0j4 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6683_valid endpointValue6684_valid endpointPass6683_4
private theorem n6683_0_0j10 : SpanFeatureComponent (atomOwner ⟨6683,by decide⟩) 130 (⟨219608303,335544320,by decide,by decide⟩ : ℚ) (⟨57905083,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6683_valid endpointValue6684_valid endpointPass6683_10
theorem atomReplay6683 : Numerics.SpanFeatureBounds (atomOwner ⟨6683,by decide⟩) (atomSpan ⟨6683,by decide⟩) (atomLeft ⟨6683,by decide⟩) (atomRight ⟨6683,by decide⟩) := by
  have hs : atomSpan ⟨6683,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6683,by decide⟩ = (⟨219608303,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6683,by decide⟩ = (⟨57905083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6683_0_0j0
  · exact n6683_0_0j1
  · exact n6683_0_0j2
  · exact n6683_0_0j3
  · exact n6683_0_0j4
  · exact n6683_0_0j5
  · exact n6683_0_0j6
  · exact n6683_0_0j7
  · exact n6683_0_0j8
  · exact n6683_0_0j9
  · exact n6683_0_0j10
private theorem n6684_0_0j0 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t0
private theorem n6684_0_0j1 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t1
private theorem n6684_0_0j2 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t2
private theorem n6684_0_0j3 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t3
private theorem n6684_0_0j5 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t5
private theorem n6684_0_0j6 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6684_0_0v (fun _ => activeSpan130) n6684_0_0t6
private theorem n6684_0_0j7 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t7
private theorem n6684_0_0j8 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t8
private theorem n6684_0_0j9 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6684_0_0v (by simp) n6684_0_0t9
private theorem n6684_0_0j4 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6684_valid endpointValue6685_valid endpointPass6684_4
private theorem n6684_0_0j10 : SpanFeatureComponent (atomOwner ⟨6684,by decide⟩) 130 (⟨57905083,88473600,by decide,by decide⟩ : ℚ) (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6684_valid endpointValue6685_valid endpointPass6684_10
theorem atomReplay6684 : Numerics.SpanFeatureBounds (atomOwner ⟨6684,by decide⟩) (atomSpan ⟨6684,by decide⟩) (atomLeft ⟨6684,by decide⟩) (atomRight ⟨6684,by decide⟩) := by
  have hs : atomSpan ⟨6684,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6684,by decide⟩ = (⟨57905083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6684,by decide⟩ = (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6684_0_0j0
  · exact n6684_0_0j1
  · exact n6684_0_0j2
  · exact n6684_0_0j3
  · exact n6684_0_0j4
  · exact n6684_0_0j5
  · exact n6684_0_0j6
  · exact n6684_0_0j7
  · exact n6684_0_0j8
  · exact n6684_0_0j9
  · exact n6684_0_0j10
private theorem n6685_0_0j0 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t0
private theorem n6685_0_0j1 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t1
private theorem n6685_0_0j2 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t2
private theorem n6685_0_0j3 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t3
private theorem n6685_0_0j5 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t5
private theorem n6685_0_0j6 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6685_0_0v (fun _ => activeSpan130) n6685_0_0t6
private theorem n6685_0_0j7 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t7
private theorem n6685_0_0j8 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t8
private theorem n6685_0_0j9 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6685_0_0v (by simp) n6685_0_0t9
private theorem n6685_0_0j4 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6685_valid endpointValue6686_valid endpointPass6685_4
private theorem n6685_0_0j10 : SpanFeatureComponent (atomOwner ⟨6685,by decide⟩) 130 (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) (⟨137259081,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6685_valid endpointValue6686_valid endpointPass6685_10
theorem atomReplay6685 : Numerics.SpanFeatureBounds (atomOwner ⟨6685,by decide⟩) (atomSpan ⟨6685,by decide⟩) (atomLeft ⟨6685,by decide⟩) (atomRight ⟨6685,by decide⟩) := by
  have hs : atomSpan ⟨6685,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6685,by decide⟩ = (⟨5929536539,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6685,by decide⟩ = (⟨137259081,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6685_0_0j0
  · exact n6685_0_0j1
  · exact n6685_0_0j2
  · exact n6685_0_0j3
  · exact n6685_0_0j4
  · exact n6685_0_0j5
  · exact n6685_0_0j6
  · exact n6685_0_0j7
  · exact n6685_0_0j8
  · exact n6685_0_0j9
  · exact n6685_0_0j10
private theorem n6686_0_0j0 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t0
private theorem n6686_0_0j1 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t1
private theorem n6686_0_0j2 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t2
private theorem n6686_0_0j3 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t3
private theorem n6686_0_0j5 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t5
private theorem n6686_0_0j6 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6686_0_0v (fun _ => activeSpan130) n6686_0_0t6
private theorem n6686_0_0j7 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t7
private theorem n6686_0_0j8 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t8
private theorem n6686_0_0j9 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6686_0_0v (by simp) n6686_0_0t9
private theorem n6686_0_0j4 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6686_valid endpointValue6687_valid endpointPass6686_4
private theorem n6686_0_0j10 : SpanFeatureComponent (atomOwner ⟨6686,by decide⟩) 130 (⟨137259081,209715200,by decide,by decide⟩ : ℚ) (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6686_valid endpointValue6687_valid endpointPass6686_10
theorem atomReplay6686 : Numerics.SpanFeatureBounds (atomOwner ⟨6686,by decide⟩) (atomSpan ⟨6686,by decide⟩) (atomLeft ⟨6686,by decide⟩) (atomRight ⟨6686,by decide⟩) := by
  have hs : atomSpan ⟨6686,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6686,by decide⟩ = (⟨137259081,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6686,by decide⟩ = (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6686_0_0j0
  · exact n6686_0_0j1
  · exact n6686_0_0j2
  · exact n6686_0_0j3
  · exact n6686_0_0j4
  · exact n6686_0_0j5
  · exact n6686_0_0j6
  · exact n6686_0_0j7
  · exact n6686_0_0j8
  · exact n6686_0_0j9
  · exact n6686_0_0j10
private theorem n6687_0_0j0 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t0
private theorem n6687_0_0j1 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t1
private theorem n6687_0_0j2 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t2
private theorem n6687_0_0j3 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t3
private theorem n6687_0_0j5 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t5
private theorem n6687_0_0j6 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6687_0_0v (fun _ => activeSpan130) n6687_0_0t6
private theorem n6687_0_0j7 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t7
private theorem n6687_0_0j8 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t8
private theorem n6687_0_0j9 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6687_0_0v (by simp) n6687_0_0t9
private theorem n6687_0_0j4 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6687_valid endpointValue6688_valid endpointPass6687_4
private theorem n6687_0_0j10 : SpanFeatureComponent (atomOwner ⟨6687,by decide⟩) 130 (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) (⟨92651609,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6687_valid endpointValue6688_valid endpointPass6687_10
theorem atomReplay6687 : Numerics.SpanFeatureBounds (atomOwner ⟨6687,by decide⟩) (atomSpan ⟨6687,by decide⟩) (atomLeft ⟨6687,by decide⟩) (atomRight ⟨6687,by decide⟩) := by
  have hs : atomSpan ⟨6687,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6687,by decide⟩ = (⟨29648238893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6687,by decide⟩ = (⟨92651609,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6687_0_0j0
  · exact n6687_0_0j1
  · exact n6687_0_0j2
  · exact n6687_0_0j3
  · exact n6687_0_0j4
  · exact n6687_0_0j5
  · exact n6687_0_0j6
  · exact n6687_0_0j7
  · exact n6687_0_0j8
  · exact n6687_0_0j9
  · exact n6687_0_0j10

theorem replayPart208 : CoversIndices AtomReplayed 6656 6688 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6656 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6656
  · intro h
    exact atomReplay6657
  · intro h
    exact atomReplay6658
  · intro h
    exact atomReplay6659
  · intro h
    exact atomReplay6660
  · intro h
    exact atomReplay6661
  · intro h
    exact atomReplay6662
  · intro h
    exact atomReplay6663
  · intro h
    exact atomReplay6664
  · intro h
    exact atomReplay6665
  · intro h
    exact atomReplay6666
  · intro h
    exact atomReplay6667
  · intro h
    exact atomReplay6668
  · intro h
    exact atomReplay6669
  · intro h
    exact atomReplay6670
  · intro h
    exact atomReplay6671
  · intro h
    exact atomReplay6672
  · intro h
    exact atomReplay6673
  · intro h
    exact atomReplay6674
  · intro h
    exact atomReplay6675
  · intro h
    exact atomReplay6676
  · intro h
    exact atomReplay6677
  · intro h
    exact atomReplay6678
  · intro h
    exact atomReplay6679
  · intro h
    exact atomReplay6680
  · intro h
    exact atomReplay6681
  · intro h
    exact atomReplay6682
  · intro h
    exact atomReplay6683
  · intro h
    exact atomReplay6684
  · intro h
    exact atomReplay6685
  · intro h
    exact atomReplay6686
  · intro h
    exact atomReplay6687
end Frankl.CertificateFeature
