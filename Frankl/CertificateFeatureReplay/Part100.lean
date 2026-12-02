import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part100
import Frankl.CertificateFeatureReplay.Part098
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3200_0_0j0 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t0
private theorem n3200_0_0j1 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t1
private theorem n3200_0_0j2 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t2
private theorem n3200_0_0j3 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t3
private theorem n3200_0_0j5 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t5
private theorem n3200_0_0j6 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3200_0_0v (fun _ => activeSpan125) n3200_0_0t6
private theorem n3200_0_0j7 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t7
private theorem n3200_0_0j8 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t8
private theorem n3200_0_0j9 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3200_0_0v (by simp) n3200_0_0t9
private theorem n3200_0_0j4 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3200_valid endpointValue3201_valid endpointPass3200_4
private theorem n3200_0_0j10 : SpanFeatureComponent (atomOwner ⟨3200,by decide⟩) 125 (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3200_valid endpointValue3201_valid endpointPass3200_10
theorem atomReplay3200 : Numerics.SpanFeatureBounds (atomOwner ⟨3200,by decide⟩) (atomSpan ⟨3200,by decide⟩) (atomLeft ⟨3200,by decide⟩) (atomRight ⟨3200,by decide⟩) := by
  have hs : atomSpan ⟨3200,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3200,by decide⟩ = (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3200,by decide⟩ = (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3200_0_0j0
  · exact n3200_0_0j1
  · exact n3200_0_0j2
  · exact n3200_0_0j3
  · exact n3200_0_0j4
  · exact n3200_0_0j5
  · exact n3200_0_0j6
  · exact n3200_0_0j7
  · exact n3200_0_0j8
  · exact n3200_0_0j9
  · exact n3200_0_0j10
private theorem n3201_0_0j0 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t0
private theorem n3201_0_0j1 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t1
private theorem n3201_0_0j2 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t2
private theorem n3201_0_0j3 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t3
private theorem n3201_0_0j5 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t5
private theorem n3201_0_0j6 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3201_0_0v (fun _ => activeSpan125) n3201_0_0t6
private theorem n3201_0_0j7 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t7
private theorem n3201_0_0j8 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t8
private theorem n3201_0_0j9 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3201_0_0v (by simp) n3201_0_0t9
private theorem n3201_0_0j4 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3201_valid endpointValue3202_valid endpointPass3201_4
private theorem n3201_0_0j10 : SpanFeatureComponent (atomOwner ⟨3201,by decide⟩) 125 (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) (⟨42029451,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3201_valid endpointValue3202_valid endpointPass3201_10
theorem atomReplay3201 : Numerics.SpanFeatureBounds (atomOwner ⟨3201,by decide⟩) (atomSpan ⟨3201,by decide⟩) (atomLeft ⟨3201,by decide⟩) (atomRight ⟨3201,by decide⟩) := by
  have hs : atomSpan ⟨3201,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3201,by decide⟩ = (⟨3546185921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3201,by decide⟩ = (⟨42029451,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3201_0_0j0
  · exact n3201_0_0j1
  · exact n3201_0_0j2
  · exact n3201_0_0j3
  · exact n3201_0_0j4
  · exact n3201_0_0j5
  · exact n3201_0_0j6
  · exact n3201_0_0j7
  · exact n3201_0_0j8
  · exact n3201_0_0j9
  · exact n3201_0_0j10
private theorem n3202_0_0j0 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t0
private theorem n3202_0_0j1 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t1
private theorem n3202_0_0j2 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t2
private theorem n3202_0_0j3 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t3
private theorem n3202_0_0j5 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t5
private theorem n3202_0_0j6 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3202_0_0v (fun _ => activeSpan125) n3202_0_0t6
private theorem n3202_0_0j7 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t7
private theorem n3202_0_0j8 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t8
private theorem n3202_0_0j9 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3202_0_0v (by simp) n3202_0_0t9
private theorem n3202_0_0j4 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3202_valid endpointValue3203_valid endpointPass3202_4
private theorem n3202_0_0j10 : SpanFeatureComponent (atomOwner ⟨3202,by decide⟩) 125 (⟨42029451,67108864,by decide,by decide⟩ : ℚ) (⟨1691,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3202_valid endpointValue3203_valid endpointPass3202_10
theorem atomReplay3202 : Numerics.SpanFeatureBounds (atomOwner ⟨3202,by decide⟩) (atomSpan ⟨3202,by decide⟩) (atomLeft ⟨3202,by decide⟩) (atomRight ⟨3202,by decide⟩) := by
  have hs : atomSpan ⟨3202,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3202,by decide⟩ = (⟨42029451,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3202,by decide⟩ = (⟨1691,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3202_0_0j0
  · exact n3202_0_0j1
  · exact n3202_0_0j2
  · exact n3202_0_0j3
  · exact n3202_0_0j4
  · exact n3202_0_0j5
  · exact n3202_0_0j6
  · exact n3202_0_0j7
  · exact n3202_0_0j8
  · exact n3202_0_0j9
  · exact n3202_0_0j10
private theorem n3203_0_0j0 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t0
private theorem n3203_0_0j1 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t1
private theorem n3203_0_0j2 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t2
private theorem n3203_0_0j3 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t3
private theorem n3203_0_0j5 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t5
private theorem n3203_0_0j6 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3203_0_0v (fun _ => activeSpan125) n3203_0_0t6
private theorem n3203_0_0j7 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t7
private theorem n3203_0_0j8 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t8
private theorem n3203_0_0j9 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3203_0_0v (by simp) n3203_0_0t9
private theorem n3203_0_0j4 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3203_valid endpointValue3204_valid endpointPass3203_4
private theorem n3203_0_0j10 : SpanFeatureComponent (atomOwner ⟨3203,by decide⟩) 125 (⟨1691,2700,by decide,by decide⟩ : ℚ) (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3203_valid endpointValue3204_valid endpointPass3203_10
theorem atomReplay3203 : Numerics.SpanFeatureBounds (atomOwner ⟨3203,by decide⟩) (atomSpan ⟨3203,by decide⟩) (atomLeft ⟨3203,by decide⟩) (atomRight ⟨3203,by decide⟩) := by
  have hs : atomSpan ⟨3203,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3203,by decide⟩ = (⟨1691,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3203,by decide⟩ = (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3203_0_0j0
  · exact n3203_0_0j1
  · exact n3203_0_0j2
  · exact n3203_0_0j3
  · exact n3203_0_0j4
  · exact n3203_0_0j5
  · exact n3203_0_0j6
  · exact n3203_0_0j7
  · exact n3203_0_0j8
  · exact n3203_0_0j9
  · exact n3203_0_0j10
private theorem n3204_0_0j0 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t0
private theorem n3204_0_0j1 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t1
private theorem n3204_0_0j2 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t2
private theorem n3204_0_0j3 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t3
private theorem n3204_0_0j5 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t5
private theorem n3204_0_0j6 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3204_0_0v (fun _ => activeSpan125) n3204_0_0t6
private theorem n3204_0_0j7 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t7
private theorem n3204_0_0j8 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t8
private theorem n3204_0_0j9 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3204_0_0v (by simp) n3204_0_0t9
private theorem n3204_0_0j4 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3204_valid endpointValue3205_valid endpointPass3204_4
private theorem n3204_0_0j10 : SpanFeatureComponent (atomOwner ⟨3204,by decide⟩) 125 (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) (⟨131347501,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3204_valid endpointValue3205_valid endpointPass3204_10
theorem atomReplay3204 : Numerics.SpanFeatureBounds (atomOwner ⟨3204,by decide⟩) (atomSpan ⟨3204,by decide⟩) (atomLeft ⟨3204,by decide⟩) (atomRight ⟨3204,by decide⟩) := by
  have hs : atomSpan ⟨3204,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3204,by decide⟩ = (⟨5674133171,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3204,by decide⟩ = (⟨131347501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3204_0_0j0
  · exact n3204_0_0j1
  · exact n3204_0_0j2
  · exact n3204_0_0j3
  · exact n3204_0_0j4
  · exact n3204_0_0j5
  · exact n3204_0_0j6
  · exact n3204_0_0j7
  · exact n3204_0_0j8
  · exact n3204_0_0j9
  · exact n3204_0_0j10
private theorem n3205_0_0j0 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t0
private theorem n3205_0_0j1 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t1
private theorem n3205_0_0j2 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t2
private theorem n3205_0_0j3 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t3
private theorem n3205_0_0j5 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t5
private theorem n3205_0_0j6 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3205_0_0v (fun _ => activeSpan125) n3205_0_0t6
private theorem n3205_0_0j7 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t7
private theorem n3205_0_0j8 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t8
private theorem n3205_0_0j9 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3205_0_0v (by simp) n3205_0_0t9
private theorem n3205_0_0j4 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3205_valid endpointValue3206_valid endpointPass3205_4
private theorem n3205_0_0j10 : SpanFeatureComponent (atomOwner ⟨3205,by decide⟩) 125 (⟨131347501,209715200,by decide,by decide⟩ : ℚ) (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3205_valid endpointValue3206_valid endpointPass3205_10
theorem atomReplay3205 : Numerics.SpanFeatureBounds (atomOwner ⟨3205,by decide⟩) (atomSpan ⟨3205,by decide⟩) (atomLeft ⟨3205,by decide⟩) (atomRight ⟨3205,by decide⟩) := by
  have hs : atomSpan ⟨3205,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3205,by decide⟩ = (⟨131347501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3205,by decide⟩ = (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3205_0_0j0
  · exact n3205_0_0j1
  · exact n3205_0_0j2
  · exact n3205_0_0j3
  · exact n3205_0_0j4
  · exact n3205_0_0j5
  · exact n3205_0_0j6
  · exact n3205_0_0j7
  · exact n3205_0_0j8
  · exact n3205_0_0j9
  · exact n3205_0_0j10
private theorem n3206_0_0j0 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t0
private theorem n3206_0_0j1 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t1
private theorem n3206_0_0j2 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t2
private theorem n3206_0_0j3 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t3
private theorem n3206_0_0j5 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t5
private theorem n3206_0_0j6 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3206_0_0v (fun _ => activeSpan125) n3206_0_0t6
private theorem n3206_0_0j7 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t7
private theorem n3206_0_0j8 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t8
private theorem n3206_0_0j9 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3206_0_0v (by simp) n3206_0_0t9
private theorem n3206_0_0j4 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3206_valid endpointValue3207_valid endpointPass3206_4
private theorem n3206_0_0j10 : SpanFeatureComponent (atomOwner ⟨3206,by decide⟩) 125 (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) (⟨17732407,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3206_valid endpointValue3207_valid endpointPass3206_10
theorem atomReplay3206 : Numerics.SpanFeatureBounds (atomOwner ⟨3206,by decide⟩) (atomSpan ⟨3206,by decide⟩) (atomLeft ⟨3206,by decide⟩) (atomRight ⟨3206,by decide⟩) := by
  have hs : atomSpan ⟨3206,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3206,by decide⟩ = (⟨28371455333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3206,by decide⟩ = (⟨17732407,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3206_0_0j0
  · exact n3206_0_0j1
  · exact n3206_0_0j2
  · exact n3206_0_0j3
  · exact n3206_0_0j4
  · exact n3206_0_0j5
  · exact n3206_0_0j6
  · exact n3206_0_0j7
  · exact n3206_0_0j8
  · exact n3206_0_0j9
  · exact n3206_0_0j10
private theorem n3207_0_0j0 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t0
private theorem n3207_0_0j1 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t1
private theorem n3207_0_0j2 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t2
private theorem n3207_0_0j3 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t3
private theorem n3207_0_0j5 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t5
private theorem n3207_0_0j6 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3207_0_0v (fun _ => activeSpan125) n3207_0_0t6
private theorem n3207_0_0j7 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t7
private theorem n3207_0_0j8 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t8
private theorem n3207_0_0j9 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3207_0_0v (by simp) n3207_0_0t9
private theorem n3207_0_0j4 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3207_valid endpointValue3208_valid endpointPass3207_4
private theorem n3207_0_0j10 : SpanFeatureComponent (atomOwner ⟨3207,by decide⟩) 125 (⟨17732407,28311552,by decide,by decide⟩ : ℚ) (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3207_valid endpointValue3208_valid endpointPass3207_10
theorem atomReplay3207 : Numerics.SpanFeatureBounds (atomOwner ⟨3207,by decide⟩) (atomSpan ⟨3207,by decide⟩) (atomLeft ⟨3207,by decide⟩) (atomRight ⟨3207,by decide⟩) := by
  have hs : atomSpan ⟨3207,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3207,by decide⟩ = (⟨17732407,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3207,by decide⟩ = (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3207_0_0j0
  · exact n3207_0_0j1
  · exact n3207_0_0j2
  · exact n3207_0_0j3
  · exact n3207_0_0j4
  · exact n3207_0_0j5
  · exact n3207_0_0j6
  · exact n3207_0_0j7
  · exact n3207_0_0j8
  · exact n3207_0_0j9
  · exact n3207_0_0j10
private theorem n3208_0_0j0 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t0
private theorem n3208_0_0j1 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t1
private theorem n3208_0_0j2 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t2
private theorem n3208_0_0j3 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t3
private theorem n3208_0_0j5 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t5
private theorem n3208_0_0j6 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3208_0_0v (fun _ => activeSpan125) n3208_0_0t6
private theorem n3208_0_0j7 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t7
private theorem n3208_0_0j8 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t8
private theorem n3208_0_0j9 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3208_0_0v (by simp) n3208_0_0t9
private theorem n3208_0_0j4 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3208_valid endpointValue3209_valid endpointPass3208_4
private theorem n3208_0_0j10 : SpanFeatureComponent (atomOwner ⟨3208,by decide⟩) 125 (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3208_valid endpointValue3209_valid endpointPass3208_10
theorem atomReplay3208 : Numerics.SpanFeatureBounds (atomOwner ⟨3208,by decide⟩) (atomSpan ⟨3208,by decide⟩) (atomLeft ⟨3208,by decide⟩) (atomRight ⟨3208,by decide⟩) := by
  have hs : atomSpan ⟨3208,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3208,by decide⟩ = (⟨1050823993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3208,by decide⟩ = (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3208_0_0j0
  · exact n3208_0_0j1
  · exact n3208_0_0j2
  · exact n3208_0_0j3
  · exact n3208_0_0j4
  · exact n3208_0_0j5
  · exact n3208_0_0j6
  · exact n3208_0_0j7
  · exact n3208_0_0j8
  · exact n3208_0_0j9
  · exact n3208_0_0j10
private theorem n3209_0_0j0 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t0
private theorem n3209_0_0j1 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t1
private theorem n3209_0_0j2 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t2
private theorem n3209_0_0j3 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t3
private theorem n3209_0_0j5 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t5
private theorem n3209_0_0j6 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3209_0_0v (fun _ => activeSpan125) n3209_0_0t6
private theorem n3209_0_0j7 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t7
private theorem n3209_0_0j8 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t8
private theorem n3209_0_0j9 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3209_0_0v (by simp) n3209_0_0t9
private theorem n3209_0_0j4 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3209_valid endpointValue3210_valid endpointPass3209_4
private theorem n3209_0_0j10 : SpanFeatureComponent (atomOwner ⟨3209,by decide⟩) 125 (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3209_valid endpointValue3210_valid endpointPass3209_10
theorem atomReplay3209 : Numerics.SpanFeatureBounds (atomOwner ⟨3209,by decide⟩) (atomSpan ⟨3209,by decide⟩) (atomLeft ⟨3209,by decide⟩) (atomRight ⟨3209,by decide⟩) := by
  have hs : atomSpan ⟨3209,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3209,by decide⟩ = (⟨709316129,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3209,by decide⟩ = (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3209_0_0j0
  · exact n3209_0_0j1
  · exact n3209_0_0j2
  · exact n3209_0_0j3
  · exact n3209_0_0j4
  · exact n3209_0_0j5
  · exact n3209_0_0j6
  · exact n3209_0_0j7
  · exact n3209_0_0j8
  · exact n3209_0_0j9
  · exact n3209_0_0j10
private theorem n3210_0_0j0 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t0
private theorem n3210_0_0j1 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t1
private theorem n3210_0_0j2 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t2
private theorem n3210_0_0j3 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t3
private theorem n3210_0_0j5 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t5
private theorem n3210_0_0j6 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3210_0_0v (fun _ => activeSpan125) n3210_0_0t6
private theorem n3210_0_0j7 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t7
private theorem n3210_0_0j8 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t8
private theorem n3210_0_0j9 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3210_0_0v (by simp) n3210_0_0t9
private theorem n3210_0_0j4 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3210_valid endpointValue3211_valid endpointPass3210_4
private theorem n3210_0_0j10 : SpanFeatureComponent (atomOwner ⟨3210,by decide⟩) 125 (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) (⟨2052477,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3210_valid endpointValue3211_valid endpointPass3210_10
theorem atomReplay3210 : Numerics.SpanFeatureBounds (atomOwner ⟨3210,by decide⟩) (atomSpan ⟨3210,by decide⟩) (atomLeft ⟨3210,by decide⟩) (atomRight ⟨3210,by decide⟩) := by
  have hs : atomSpan ⟨3210,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3210,by decide⟩ = (⟨28373043241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3210,by decide⟩ = (⟨2052477,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3210_0_0j0
  · exact n3210_0_0j1
  · exact n3210_0_0j2
  · exact n3210_0_0j3
  · exact n3210_0_0j4
  · exact n3210_0_0j5
  · exact n3210_0_0j6
  · exact n3210_0_0j7
  · exact n3210_0_0j8
  · exact n3210_0_0j9
  · exact n3210_0_0j10
private theorem n3211_0_0j0 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t0
private theorem n3211_0_0j1 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t1
private theorem n3211_0_0j2 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t2
private theorem n3211_0_0j3 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t3
private theorem n3211_0_0j5 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t5
private theorem n3211_0_0j6 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3211_0_0v (fun _ => activeSpan125) n3211_0_0t6
private theorem n3211_0_0j7 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t7
private theorem n3211_0_0j8 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t8
private theorem n3211_0_0j9 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3211_0_0v (by simp) n3211_0_0t9
private theorem n3211_0_0j4 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3211_valid endpointValue3212_valid endpointPass3211_4
private theorem n3211_0_0j10 : SpanFeatureComponent (atomOwner ⟨3211,by decide⟩) 125 (⟨2052477,3276800,by decide,by decide⟩ : ℚ) (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3211_valid endpointValue3212_valid endpointPass3211_10
theorem atomReplay3211 : Numerics.SpanFeatureBounds (atomOwner ⟨3211,by decide⟩) (atomSpan ⟨3211,by decide⟩) (atomLeft ⟨3211,by decide⟩) (atomRight ⟨3211,by decide⟩) := by
  have hs : atomSpan ⟨3211,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3211,by decide⟩ = (⟨2052477,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3211,by decide⟩ = (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3211_0_0j0
  · exact n3211_0_0j1
  · exact n3211_0_0j2
  · exact n3211_0_0j3
  · exact n3211_0_0j4
  · exact n3211_0_0j5
  · exact n3211_0_0j6
  · exact n3211_0_0j7
  · exact n3211_0_0j8
  · exact n3211_0_0j9
  · exact n3211_0_0j10
private theorem n3212_0_0j0 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t0
private theorem n3212_0_0j1 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t1
private theorem n3212_0_0j2 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t2
private theorem n3212_0_0j3 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t3
private theorem n3212_0_0j5 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t5
private theorem n3212_0_0j6 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3212_0_0v (fun _ => activeSpan125) n3212_0_0t6
private theorem n3212_0_0j7 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t7
private theorem n3212_0_0j8 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t8
private theorem n3212_0_0j9 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3212_0_0v (by simp) n3212_0_0t9
private theorem n3212_0_0j4 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3212_valid endpointValue3213_valid endpointPass3212_4
private theorem n3212_0_0j10 : SpanFeatureComponent (atomOwner ⟨3212,by decide⟩) 125 (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3212_valid endpointValue3213_valid endpointPass3212_10
theorem atomReplay3212 : Numerics.SpanFeatureBounds (atomOwner ⟨3212,by decide⟩) (atomSpan ⟨3212,by decide⟩) (atomLeft ⟨3212,by decide⟩) (atomRight ⟨3212,by decide⟩) := by
  have hs : atomSpan ⟨3212,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3212,by decide⟩ = (⟨1134953663,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3212,by decide⟩ = (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3212_0_0j0
  · exact n3212_0_0j1
  · exact n3212_0_0j2
  · exact n3212_0_0j3
  · exact n3212_0_0j4
  · exact n3212_0_0j5
  · exact n3212_0_0j6
  · exact n3212_0_0j7
  · exact n3212_0_0j8
  · exact n3212_0_0j9
  · exact n3212_0_0j10
private theorem n3213_0_0j0 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t0
private theorem n3213_0_0j1 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t1
private theorem n3213_0_0j2 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t2
private theorem n3213_0_0j3 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t3
private theorem n3213_0_0j5 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t5
private theorem n3213_0_0j6 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3213_0_0v (fun _ => activeSpan125) n3213_0_0t6
private theorem n3213_0_0j7 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t7
private theorem n3213_0_0j8 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t8
private theorem n3213_0_0j9 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3213_0_0v (by simp) n3213_0_0t9
private theorem n3213_0_0j4 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3213_valid endpointValue3214_valid endpointPass3213_4
private theorem n3213_0_0j10 : SpanFeatureComponent (atomOwner ⟨3213,by decide⟩) 125 (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) (⟨210182539,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3213_valid endpointValue3214_valid endpointPass3213_10
theorem atomReplay3213 : Numerics.SpanFeatureBounds (atomOwner ⟨3213,by decide⟩) (atomSpan ⟨3213,by decide⟩) (atomLeft ⟨3213,by decide⟩) (atomRight ⟨3213,by decide⟩) := by
  have hs : atomSpan ⟨3213,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3213,by decide⟩ = (⟨3546780227,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3213,by decide⟩ = (⟨210182539,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3213_0_0j0
  · exact n3213_0_0j1
  · exact n3213_0_0j2
  · exact n3213_0_0j3
  · exact n3213_0_0j4
  · exact n3213_0_0j5
  · exact n3213_0_0j6
  · exact n3213_0_0j7
  · exact n3213_0_0j8
  · exact n3213_0_0j9
  · exact n3213_0_0j10
private theorem n3214_0_0j0 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t0
private theorem n3214_0_0j1 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t1
private theorem n3214_0_0j2 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t2
private theorem n3214_0_0j3 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t3
private theorem n3214_0_0j5 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t5
private theorem n3214_0_0j6 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3214_0_0v (fun _ => activeSpan125) n3214_0_0t6
private theorem n3214_0_0j7 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t7
private theorem n3214_0_0j8 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t8
private theorem n3214_0_0j9 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3214_0_0v (by simp) n3214_0_0t9
private theorem n3214_0_0j4 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3214_valid endpointValue3215_valid endpointPass3214_4
private theorem n3214_0_0j10 : SpanFeatureComponent (atomOwner ⟨3214,by decide⟩) 125 (⟨210182539,335544320,by decide,by decide⟩ : ℚ) (⟨443360069,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3214_valid endpointValue3215_valid endpointPass3214_10
theorem atomReplay3214 : Numerics.SpanFeatureBounds (atomOwner ⟨3214,by decide⟩) (atomSpan ⟨3214,by decide⟩) (atomLeft ⟨3214,by decide⟩) (atomRight ⟨3214,by decide⟩) := by
  have hs : atomSpan ⟨3214,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3214,by decide⟩ = (⟨210182539,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3214,by decide⟩ = (⟨443360069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3214_0_0j0
  · exact n3214_0_0j1
  · exact n3214_0_0j2
  · exact n3214_0_0j3
  · exact n3214_0_0j4
  · exact n3214_0_0j5
  · exact n3214_0_0j6
  · exact n3214_0_0j7
  · exact n3214_0_0j8
  · exact n3214_0_0j9
  · exact n3214_0_0j10
private theorem n3215_0_0j0 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t0
private theorem n3215_0_0j1 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t1
private theorem n3215_0_0j2 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t2
private theorem n3215_0_0j3 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t3
private theorem n3215_0_0j5 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t5
private theorem n3215_0_0j6 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3215_0_0v (fun _ => activeSpan125) n3215_0_0t6
private theorem n3215_0_0j7 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t7
private theorem n3215_0_0j8 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t8
private theorem n3215_0_0j9 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3215_0_0v (by simp) n3215_0_0t9
private theorem n3215_0_0j4 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3215_valid endpointValue3216_valid endpointPass3215_4
private theorem n3215_0_0j10 : SpanFeatureComponent (atomOwner ⟨3215,by decide⟩) 125 (⟨443360069,707788800,by decide,by decide⟩ : ℚ) (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3215_valid endpointValue3216_valid endpointPass3215_10
theorem atomReplay3215 : Numerics.SpanFeatureBounds (atomOwner ⟨3215,by decide⟩) (atomSpan ⟨3215,by decide⟩) (atomLeft ⟨3215,by decide⟩) (atomRight ⟨3215,by decide⟩) := by
  have hs : atomSpan ⟨3215,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3215,by decide⟩ = (⟨443360069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3215,by decide⟩ = (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3215_0_0j0
  · exact n3215_0_0j1
  · exact n3215_0_0j2
  · exact n3215_0_0j3
  · exact n3215_0_0j4
  · exact n3215_0_0j5
  · exact n3215_0_0j6
  · exact n3215_0_0j7
  · exact n3215_0_0j8
  · exact n3215_0_0j9
  · exact n3215_0_0j10
private theorem n3216_0_0j0 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t0
private theorem n3216_0_0j1 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t1
private theorem n3216_0_0j2 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t2
private theorem n3216_0_0j3 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t3
private theorem n3216_0_0j5 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t5
private theorem n3216_0_0j6 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3216_0_0v (fun _ => activeSpan125) n3216_0_0t6
private theorem n3216_0_0j7 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t7
private theorem n3216_0_0j8 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t8
private theorem n3216_0_0j9 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3216_0_0v (by simp) n3216_0_0t9
private theorem n3216_0_0j4 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3216_valid endpointValue3217_valid endpointPass3216_4
private theorem n3216_0_0j10 : SpanFeatureComponent (atomOwner ⟨3216,by decide⟩) 125 (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) (⟨5254787,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3216_valid endpointValue3217_valid endpointPass3216_10
theorem atomReplay3216 : Numerics.SpanFeatureBounds (atomOwner ⟨3216,by decide⟩) (atomSpan ⟨3216,by decide⟩) (atomLeft ⟨3216,by decide⟩) (atomRight ⟨3216,by decide⟩) := by
  have hs : atomSpan ⟨3216,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3216,by decide⟩ = (⟨28375446763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3216,by decide⟩ = (⟨5254787,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3216_0_0j0
  · exact n3216_0_0j1
  · exact n3216_0_0j2
  · exact n3216_0_0j3
  · exact n3216_0_0j4
  · exact n3216_0_0j5
  · exact n3216_0_0j6
  · exact n3216_0_0j7
  · exact n3216_0_0j8
  · exact n3216_0_0j9
  · exact n3216_0_0j10
private theorem n3217_0_0j0 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t0
private theorem n3217_0_0j1 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t1
private theorem n3217_0_0j2 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t2
private theorem n3217_0_0j3 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t3
private theorem n3217_0_0j5 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t5
private theorem n3217_0_0j6 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3217_0_0v (fun _ => activeSpan125) n3217_0_0t6
private theorem n3217_0_0j7 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t7
private theorem n3217_0_0j8 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t8
private theorem n3217_0_0j9 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3217_0_0v (by simp) n3217_0_0t9
private theorem n3217_0_0j4 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3217_valid endpointValue3218_valid endpointPass3217_4
private theorem n3217_0_0j10 : SpanFeatureComponent (atomOwner ⟨3217,by decide⟩) 125 (⟨5254787,8388608,by decide,by decide⟩ : ℚ) (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3217_valid endpointValue3218_valid endpointPass3217_10
theorem atomReplay3217 : Numerics.SpanFeatureBounds (atomOwner ⟨3217,by decide⟩) (atomSpan ⟨3217,by decide⟩) (atomLeft ⟨3217,by decide⟩) (atomRight ⟨3217,by decide⟩) := by
  have hs : atomSpan ⟨3217,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3217,by decide⟩ = (⟨5254787,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3217,by decide⟩ = (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3217_0_0j0
  · exact n3217_0_0j1
  · exact n3217_0_0j2
  · exact n3217_0_0j3
  · exact n3217_0_0j4
  · exact n3217_0_0j5
  · exact n3217_0_0j6
  · exact n3217_0_0j7
  · exact n3217_0_0j8
  · exact n3217_0_0j9
  · exact n3217_0_0j10
private theorem n3218_0_0j0 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t0
private theorem n3218_0_0j1 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t1
private theorem n3218_0_0j2 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t2
private theorem n3218_0_0j3 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t3
private theorem n3218_0_0j5 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t5
private theorem n3218_0_0j6 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3218_0_0v (fun _ => activeSpan125) n3218_0_0t6
private theorem n3218_0_0j7 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t7
private theorem n3218_0_0j8 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t8
private theorem n3218_0_0j9 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3218_0_0v (by simp) n3218_0_0t9
private theorem n3218_0_0j4 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3218_valid endpointValue3219_valid endpointPass3218_4
private theorem n3218_0_0j10 : SpanFeatureComponent (atomOwner ⟨3218,by decide⟩) 125 (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) (⟨1385579,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3218_valid endpointValue3219_valid endpointPass3218_10
theorem atomReplay3218 : Numerics.SpanFeatureBounds (atomOwner ⟨3218,by decide⟩) (atomSpan ⟨3218,by decide⟩) (atomLeft ⟨3218,by decide⟩) (atomRight ⟨3218,by decide⟩) := by
  have hs : atomSpan ⟨3218,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3218,by decide⟩ = (⟨28376253521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3218,by decide⟩ = (⟨1385579,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3218_0_0j0
  · exact n3218_0_0j1
  · exact n3218_0_0j2
  · exact n3218_0_0j3
  · exact n3218_0_0j4
  · exact n3218_0_0j5
  · exact n3218_0_0j6
  · exact n3218_0_0j7
  · exact n3218_0_0j8
  · exact n3218_0_0j9
  · exact n3218_0_0j10
private theorem n3219_0_0j0 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t0
private theorem n3219_0_0j1 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t1
private theorem n3219_0_0j2 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t2
private theorem n3219_0_0j3 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t3
private theorem n3219_0_0j5 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t5
private theorem n3219_0_0j6 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3219_0_0v (fun _ => activeSpan125) n3219_0_0t6
private theorem n3219_0_0j7 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t7
private theorem n3219_0_0j8 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t8
private theorem n3219_0_0j9 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3219_0_0v (by simp) n3219_0_0t9
private theorem n3219_0_0j4 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3219_valid endpointValue3220_valid endpointPass3219_4
private theorem n3219_0_0j10 : SpanFeatureComponent (atomOwner ⟨3219,by decide⟩) 125 (⟨1385579,2211840,by decide,by decide⟩ : ℚ) (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3219_valid endpointValue3220_valid endpointPass3219_10
theorem atomReplay3219 : Numerics.SpanFeatureBounds (atomOwner ⟨3219,by decide⟩) (atomSpan ⟨3219,by decide⟩) (atomLeft ⟨3219,by decide⟩) (atomRight ⟨3219,by decide⟩) := by
  have hs : atomSpan ⟨3219,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3219,by decide⟩ = (⟨1385579,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3219,by decide⟩ = (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3219_0_0j0
  · exact n3219_0_0j1
  · exact n3219_0_0j2
  · exact n3219_0_0j3
  · exact n3219_0_0j4
  · exact n3219_0_0j5
  · exact n3219_0_0j6
  · exact n3219_0_0j7
  · exact n3219_0_0j8
  · exact n3219_0_0j9
  · exact n3219_0_0j10
private theorem n3220_0_0j0 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t0
private theorem n3220_0_0j1 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t1
private theorem n3220_0_0j2 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t2
private theorem n3220_0_0j3 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t3
private theorem n3220_0_0j5 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t5
private theorem n3220_0_0j6 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3220_0_0v (fun _ => activeSpan125) n3220_0_0t6
private theorem n3220_0_0j7 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t7
private theorem n3220_0_0j8 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t8
private theorem n3220_0_0j9 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3220_0_0v (by simp) n3220_0_0t9
private theorem n3220_0_0j4 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3220_valid endpointValue3221_valid endpointPass3220_4
private theorem n3220_0_0j10 : SpanFeatureComponent (atomOwner ⟨3220,by decide⟩) 125 (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3220_valid endpointValue3221_valid endpointPass3220_10
theorem atomReplay3220 : Numerics.SpanFeatureBounds (atomOwner ⟨3220,by decide⟩) (atomSpan ⟨3220,by decide⟩) (atomLeft ⟨3220,by decide⟩) (atomRight ⟨3220,by decide⟩) := by
  have hs : atomSpan ⟨3220,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3220,by decide⟩ = (⟨1051002333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3220,by decide⟩ = (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3220_0_0j0
  · exact n3220_0_0j1
  · exact n3220_0_0j2
  · exact n3220_0_0j3
  · exact n3220_0_0j4
  · exact n3220_0_0j5
  · exact n3220_0_0j6
  · exact n3220_0_0j7
  · exact n3220_0_0j8
  · exact n3220_0_0j9
  · exact n3220_0_0j10
private theorem n3221_0_0j0 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t0
private theorem n3221_0_0j1 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t1
private theorem n3221_0_0j2 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t2
private theorem n3221_0_0j3 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t3
private theorem n3221_0_0j5 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t5
private theorem n3221_0_0j6 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3221_0_0v (fun _ => activeSpan125) n3221_0_0t6
private theorem n3221_0_0j7 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t7
private theorem n3221_0_0j8 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t8
private theorem n3221_0_0j9 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3221_0_0v (by simp) n3221_0_0t9
private theorem n3221_0_0j4 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3221_valid endpointValue3222_valid endpointPass3221_4
private theorem n3221_0_0j10 : SpanFeatureComponent (atomOwner ⟨3221,by decide⟩) 125 (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3221_valid endpointValue3222_valid endpointPass3221_10
theorem atomReplay3221 : Numerics.SpanFeatureBounds (atomOwner ⟨3221,by decide⟩) (atomSpan ⟨3221,by decide⟩) (atomLeft ⟨3221,by decide⟩) (atomRight ⟨3221,by decide⟩) := by
  have hs : atomSpan ⟨3221,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3221,by decide⟩ = (⟨3547183591,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3221,by decide⟩ = (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3221_0_0j0
  · exact n3221_0_0j1
  · exact n3221_0_0j2
  · exact n3221_0_0j3
  · exact n3221_0_0j4
  · exact n3221_0_0j5
  · exact n3221_0_0j6
  · exact n3221_0_0j7
  · exact n3221_0_0j8
  · exact n3221_0_0j9
  · exact n3221_0_0j10
private theorem n3222_0_0j0 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t0
private theorem n3222_0_0j1 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t1
private theorem n3222_0_0j2 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t2
private theorem n3222_0_0j3 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t3
private theorem n3222_0_0j5 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t5
private theorem n3222_0_0j6 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3222_0_0v (fun _ => activeSpan125) n3222_0_0t6
private theorem n3222_0_0j7 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t7
private theorem n3222_0_0j8 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t8
private theorem n3222_0_0j9 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3222_0_0v (by simp) n3222_0_0t9
private theorem n3222_0_0j4 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3222_valid endpointValue3223_valid endpointPass3222_4
private theorem n3222_0_0j10 : SpanFeatureComponent (atomOwner ⟨3222,by decide⟩) 125 (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) (⟨16422617,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3222_valid endpointValue3223_valid endpointPass3222_10
theorem atomReplay3222 : Numerics.SpanFeatureBounds (atomOwner ⟨3222,by decide⟩) (atomSpan ⟨3222,by decide⟩) (atomLeft ⟨3222,by decide⟩) (atomRight ⟨3222,by decide⟩) := by
  have hs : atomSpan ⟨3222,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3222,by decide⟩ = (⟨1135115005,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3222,by decide⟩ = (⟨16422617,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3222_0_0j0
  · exact n3222_0_0j1
  · exact n3222_0_0j2
  · exact n3222_0_0j3
  · exact n3222_0_0j4
  · exact n3222_0_0j5
  · exact n3222_0_0j6
  · exact n3222_0_0j7
  · exact n3222_0_0j8
  · exact n3222_0_0j9
  · exact n3222_0_0j10
private theorem n3223_0_0j0 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t0
private theorem n3223_0_0j1 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t1
private theorem n3223_0_0j2 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t2
private theorem n3223_0_0j3 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t3
private theorem n3223_0_0j5 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t5
private theorem n3223_0_0j6 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3223_0_0v (fun _ => activeSpan125) n3223_0_0t6
private theorem n3223_0_0j7 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t7
private theorem n3223_0_0j8 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t8
private theorem n3223_0_0j9 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3223_0_0v (by simp) n3223_0_0t9
private theorem n3223_0_0j4 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3223_valid endpointValue3224_valid endpointPass3223_4
private theorem n3223_0_0j10 : SpanFeatureComponent (atomOwner ⟨3223,by decide⟩) 125 (⟨16422617,26214400,by decide,by decide⟩ : ℚ) (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3223_valid endpointValue3224_valid endpointPass3223_10
theorem atomReplay3223 : Numerics.SpanFeatureBounds (atomOwner ⟨3223,by decide⟩) (atomSpan ⟨3223,by decide⟩) (atomLeft ⟨3223,by decide⟩) (atomRight ⟨3223,by decide⟩) := by
  have hs : atomSpan ⟨3223,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3223,by decide⟩ = (⟨16422617,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3223,by decide⟩ = (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3223_0_0j0
  · exact n3223_0_0j1
  · exact n3223_0_0j2
  · exact n3223_0_0j3
  · exact n3223_0_0j4
  · exact n3223_0_0j5
  · exact n3223_0_0j6
  · exact n3223_0_0j7
  · exact n3223_0_0j8
  · exact n3223_0_0j9
  · exact n3223_0_0j10
private theorem n3224_0_0j0 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t0
private theorem n3224_0_0j1 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t1
private theorem n3224_0_0j2 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t2
private theorem n3224_0_0j3 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t3
private theorem n3224_0_0j5 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t5
private theorem n3224_0_0j6 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3224_0_0v (fun _ => activeSpan125) n3224_0_0t6
private theorem n3224_0_0j7 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t7
private theorem n3224_0_0j8 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t8
private theorem n3224_0_0j9 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3224_0_0v (by simp) n3224_0_0t9
private theorem n3224_0_0j4 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3224_valid endpointValue3225_valid endpointPass3224_4
private theorem n3224_0_0j10 : SpanFeatureComponent (atomOwner ⟨3224,by decide⟩) 125 (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3224_valid endpointValue3225_valid endpointPass3224_10
theorem atomReplay3224 : Numerics.SpanFeatureBounds (atomOwner ⟨3224,by decide⟩) (atomSpan ⟨3224,by decide⟩) (atomLeft ⟨3224,by decide⟩) (atomRight ⟨3224,by decide⟩) := by
  have hs : atomSpan ⟨3224,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3224,by decide⟩ = (⟨1135147595,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3224,by decide⟩ = (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3224_0_0j0
  · exact n3224_0_0j1
  · exact n3224_0_0j2
  · exact n3224_0_0j3
  · exact n3224_0_0j4
  · exact n3224_0_0j5
  · exact n3224_0_0j6
  · exact n3224_0_0j7
  · exact n3224_0_0j8
  · exact n3224_0_0j9
  · exact n3224_0_0j10
private theorem n3225_0_0j0 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t0
private theorem n3225_0_0j1 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t1
private theorem n3225_0_0j2 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t2
private theorem n3225_0_0j3 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t3
private theorem n3225_0_0j5 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t5
private theorem n3225_0_0j6 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3225_0_0v (fun _ => activeSpan125) n3225_0_0t6
private theorem n3225_0_0j7 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t7
private theorem n3225_0_0j8 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t8
private theorem n3225_0_0j9 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3225_0_0v (by simp) n3225_0_0t9
private theorem n3225_0_0j4 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3225_valid endpointValue3226_valid endpointPass3225_4
private theorem n3225_0_0j10 : SpanFeatureComponent (atomOwner ⟨3225,by decide⟩) 125 (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3225_valid endpointValue3226_valid endpointPass3225_10
theorem atomReplay3225 : Numerics.SpanFeatureBounds (atomOwner ⟨3225,by decide⟩) (atomSpan ⟨3225,by decide⟩) (atomLeft ⟨3225,by decide⟩) (atomRight ⟨3225,by decide⟩) := by
  have hs : atomSpan ⟨3225,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3225,by decide⟩ = (⟨3547387277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3225,by decide⟩ = (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3225_0_0j0
  · exact n3225_0_0j1
  · exact n3225_0_0j2
  · exact n3225_0_0j3
  · exact n3225_0_0j4
  · exact n3225_0_0j5
  · exact n3225_0_0j6
  · exact n3225_0_0j7
  · exact n3225_0_0j8
  · exact n3225_0_0j9
  · exact n3225_0_0j10
private theorem n3226_0_0j0 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t0
private theorem n3226_0_0j1 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t1
private theorem n3226_0_0j2 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t2
private theorem n3226_0_0j3 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t3
private theorem n3226_0_0j5 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t5
private theorem n3226_0_0j6 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3226_0_0v (fun _ => activeSpan125) n3226_0_0t6
private theorem n3226_0_0j7 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t7
private theorem n3226_0_0j8 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t8
private theorem n3226_0_0j9 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3226_0_0v (by simp) n3226_0_0t9
private theorem n3226_0_0j4 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3226_valid endpointValue3227_valid endpointPass3226_4
private theorem n3226_0_0j10 : SpanFeatureComponent (atomOwner ⟨3226,by decide⟩) 125 (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) (⟨2217181,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3226_valid endpointValue3227_valid endpointPass3226_10
theorem atomReplay3226 : Numerics.SpanFeatureBounds (atomOwner ⟨3226,by decide⟩) (atomSpan ⟨3226,by decide⟩) (atomLeft ⟨3226,by decide⟩) (atomRight ⟨3226,by decide⟩) := by
  have hs : atomSpan ⟨3226,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3226,by decide⟩ = (⟨1051092859,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3226,by decide⟩ = (⟨2217181,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3226_0_0j0
  · exact n3226_0_0j1
  · exact n3226_0_0j2
  · exact n3226_0_0j3
  · exact n3226_0_0j4
  · exact n3226_0_0j5
  · exact n3226_0_0j6
  · exact n3226_0_0j7
  · exact n3226_0_0j8
  · exact n3226_0_0j9
  · exact n3226_0_0j10
private theorem n3227_0_0j0 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t0
private theorem n3227_0_0j1 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t1
private theorem n3227_0_0j2 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t2
private theorem n3227_0_0j3 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t3
private theorem n3227_0_0j5 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t5
private theorem n3227_0_0j6 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3227_0_0v (fun _ => activeSpan125) n3227_0_0t6
private theorem n3227_0_0j7 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t7
private theorem n3227_0_0j8 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t8
private theorem n3227_0_0j9 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3227_0_0v (by simp) n3227_0_0t9
private theorem n3227_0_0j4 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3227_valid endpointValue3228_valid endpointPass3227_4
private theorem n3227_0_0j10 : SpanFeatureComponent (atomOwner ⟨3227,by decide⟩) 125 (⟨2217181,3538944,by decide,by decide⟩ : ℚ) (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3227_valid endpointValue3228_valid endpointPass3227_10
theorem atomReplay3227 : Numerics.SpanFeatureBounds (atomOwner ⟨3227,by decide⟩) (atomSpan ⟨3227,by decide⟩) (atomLeft ⟨3227,by decide⟩) (atomRight ⟨3227,by decide⟩) := by
  have hs : atomSpan ⟨3227,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3227,by decide⟩ = (⟨2217181,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3227,by decide⟩ = (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3227_0_0j0
  · exact n3227_0_0j1
  · exact n3227_0_0j2
  · exact n3227_0_0j3
  · exact n3227_0_0j4
  · exact n3227_0_0j5
  · exact n3227_0_0j6
  · exact n3227_0_0j7
  · exact n3227_0_0j8
  · exact n3227_0_0j9
  · exact n3227_0_0j10
private theorem n3228_0_0j0 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t0
private theorem n3228_0_0j1 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t1
private theorem n3228_0_0j2 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t2
private theorem n3228_0_0j3 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t3
private theorem n3228_0_0j5 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t5
private theorem n3228_0_0j6 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3228_0_0v (fun _ => activeSpan125) n3228_0_0t6
private theorem n3228_0_0j7 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t7
private theorem n3228_0_0j8 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t8
private theorem n3228_0_0j9 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3228_0_0v (by simp) n3228_0_0t9
private theorem n3228_0_0j4 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3228_valid endpointValue3229_valid endpointPass3228_4
private theorem n3228_0_0j10 : SpanFeatureComponent (atomOwner ⟨3228,by decide⟩) 125 (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) (⟨26278461,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3228_valid endpointValue3229_valid endpointPass3228_10
theorem atomReplay3228 : Numerics.SpanFeatureBounds (atomOwner ⟨3228,by decide⟩) (atomSpan ⟨3228,by decide⟩) (atomLeft ⟨3228,by decide⟩) (atomRight ⟨3228,by decide⟩) := by
  have hs : atomSpan ⟨3228,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3228,by decide⟩ = (⟨28380327031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3228,by decide⟩ = (⟨26278461,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3228_0_0j0
  · exact n3228_0_0j1
  · exact n3228_0_0j2
  · exact n3228_0_0j3
  · exact n3228_0_0j4
  · exact n3228_0_0j5
  · exact n3228_0_0j6
  · exact n3228_0_0j7
  · exact n3228_0_0j8
  · exact n3228_0_0j9
  · exact n3228_0_0j10
private theorem n3229_0_0j0 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t0
private theorem n3229_0_0j1 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t1
private theorem n3229_0_0j2 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t2
private theorem n3229_0_0j3 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t3
private theorem n3229_0_0j5 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t5
private theorem n3229_0_0j6 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3229_0_0v (fun _ => activeSpan125) n3229_0_0t6
private theorem n3229_0_0j7 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t7
private theorem n3229_0_0j8 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t8
private theorem n3229_0_0j9 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3229_0_0v (by simp) n3229_0_0t9
private theorem n3229_0_0j4 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3229_valid endpointValue3230_valid endpointPass3229_4
private theorem n3229_0_0j10 : SpanFeatureComponent (atomOwner ⟨3229,by decide⟩) 125 (⟨26278461,41943040,by decide,by decide⟩ : ℚ) (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3229_valid endpointValue3230_valid endpointPass3229_10
theorem atomReplay3229 : Numerics.SpanFeatureBounds (atomOwner ⟨3229,by decide⟩) (atomSpan ⟨3229,by decide⟩) (atomLeft ⟨3229,by decide⟩) (atomRight ⟨3229,by decide⟩) := by
  have hs : atomSpan ⟨3229,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3229,by decide⟩ = (⟨26278461,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3229,by decide⟩ = (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3229_0_0j0
  · exact n3229_0_0j1
  · exact n3229_0_0j2
  · exact n3229_0_0j3
  · exact n3229_0_0j4
  · exact n3229_0_0j5
  · exact n3229_0_0j6
  · exact n3229_0_0j7
  · exact n3229_0_0j8
  · exact n3229_0_0j9
  · exact n3229_0_0j10
private theorem n3230_0_0j0 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t0
private theorem n3230_0_0j1 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t1
private theorem n3230_0_0j2 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t2
private theorem n3230_0_0j3 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t3
private theorem n3230_0_0j5 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t5
private theorem n3230_0_0j6 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3230_0_0v (fun _ => activeSpan125) n3230_0_0t6
private theorem n3230_0_0j7 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t7
private theorem n3230_0_0j8 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t8
private theorem n3230_0_0j9 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3230_0_0v (by simp) n3230_0_0t9
private theorem n3230_0_0j4 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3230_valid endpointValue3231_valid endpointPass3230_4
private theorem n3230_0_0j10 : SpanFeatureComponent (atomOwner ⟨3230,by decide⟩) 125 (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) (⟨443461897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3230_valid endpointValue3231_valid endpointPass3230_10
theorem atomReplay3230 : Numerics.SpanFeatureBounds (atomOwner ⟨3230,by decide⟩) (atomSpan ⟨3230,by decide⟩) (atomLeft ⟨3230,by decide⟩) (atomRight ⟨3230,by decide⟩) := by
  have hs : atomSpan ⟨3230,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3230,by decide⟩ = (⟨28381149341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3230,by decide⟩ = (⟨443461897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3230_0_0j0
  · exact n3230_0_0j1
  · exact n3230_0_0j2
  · exact n3230_0_0j3
  · exact n3230_0_0j4
  · exact n3230_0_0j5
  · exact n3230_0_0j6
  · exact n3230_0_0j7
  · exact n3230_0_0j8
  · exact n3230_0_0j9
  · exact n3230_0_0j10
private theorem n3231_0_0j0 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t0
private theorem n3231_0_0j1 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t1
private theorem n3231_0_0j2 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t2
private theorem n3231_0_0j3 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t3
private theorem n3231_0_0j5 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t5
private theorem n3231_0_0j6 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3231_0_0v (fun _ => activeSpan125) n3231_0_0t6
private theorem n3231_0_0j7 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t7
private theorem n3231_0_0j8 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t8
private theorem n3231_0_0j9 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3231_0_0v (by simp) n3231_0_0t9
private theorem n3231_0_0j4 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3231_valid endpointValue3232_valid endpointPass3231_4
private theorem n3231_0_0j10 : SpanFeatureComponent (atomOwner ⟨3231,by decide⟩) 125 (⟨443461897,707788800,by decide,by decide⟩ : ℚ) (⟨42047369,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3231_valid endpointValue3232_valid endpointPass3231_10
theorem atomReplay3231 : Numerics.SpanFeatureBounds (atomOwner ⟨3231,by decide⟩) (atomSpan ⟨3231,by decide⟩) (atomLeft ⟨3231,by decide⟩) (atomRight ⟨3231,by decide⟩) := by
  have hs : atomSpan ⟨3231,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3231,by decide⟩ = (⟨443461897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3231,by decide⟩ = (⟨42047369,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3231_0_0j0
  · exact n3231_0_0j1
  · exact n3231_0_0j2
  · exact n3231_0_0j3
  · exact n3231_0_0j4
  · exact n3231_0_0j5
  · exact n3231_0_0j6
  · exact n3231_0_0j7
  · exact n3231_0_0j8
  · exact n3231_0_0j9
  · exact n3231_0_0j10

theorem replayPart100 : CoversIndices AtomReplayed 3200 3232 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3200 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3200
  · intro h
    exact atomReplay3201
  · intro h
    exact atomReplay3202
  · intro h
    exact atomReplay3203
  · intro h
    exact atomReplay3204
  · intro h
    exact atomReplay3205
  · intro h
    exact atomReplay3206
  · intro h
    exact atomReplay3207
  · intro h
    exact atomReplay3208
  · intro h
    exact atomReplay3209
  · intro h
    exact atomReplay3210
  · intro h
    exact atomReplay3211
  · intro h
    exact atomReplay3212
  · intro h
    exact atomReplay3213
  · intro h
    exact atomReplay3214
  · intro h
    exact atomReplay3215
  · intro h
    exact atomReplay3216
  · intro h
    exact atomReplay3217
  · intro h
    exact atomReplay3218
  · intro h
    exact atomReplay3219
  · intro h
    exact atomReplay3220
  · intro h
    exact atomReplay3221
  · intro h
    exact atomReplay3222
  · intro h
    exact atomReplay3223
  · intro h
    exact atomReplay3224
  · intro h
    exact atomReplay3225
  · intro h
    exact atomReplay3226
  · intro h
    exact atomReplay3227
  · intro h
    exact atomReplay3228
  · intro h
    exact atomReplay3229
  · intro h
    exact atomReplay3230
  · intro h
    exact atomReplay3231
end Frankl.CertificateFeature
