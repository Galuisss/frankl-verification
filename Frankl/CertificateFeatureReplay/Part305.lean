import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part305
import Frankl.CertificateFeatureReplay.Part303
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9760_0_0j0 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t0
private theorem n9760_0_0j1 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t1
private theorem n9760_0_0j2 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t2
private theorem n9760_0_0j3 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t3
private theorem n9760_0_0j5 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t5
private theorem n9760_0_0j6 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9760_0_0v (fun _ => activeSpan136) n9760_0_0t6
private theorem n9760_0_0j7 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t7
private theorem n9760_0_0j8 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t8
private theorem n9760_0_0j9 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9760_0_0v (by simp) n9760_0_0t9
private theorem n9760_0_0j4 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9760_valid endpointValue9761_valid endpointPass9760_4
private theorem n9760_0_0j10 : SpanFeatureComponent (atomOwner ⟨9760,by decide⟩) 136 (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) (⟨17836077,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9760_valid endpointValue9761_valid endpointPass9760_10
theorem atomReplay9760 : Numerics.SpanFeatureBounds (atomOwner ⟨9760,by decide⟩) (atomSpan ⟨9760,by decide⟩) (atomLeft ⟨9760,by decide⟩) (atomRight ⟨9760,by decide⟩) := by
  have hs : atomSpan ⟨9760,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9760,by decide⟩ = (⟨30820489957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9760,by decide⟩ = (⟨17836077,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9760_0_0j0
  · exact n9760_0_0j1
  · exact n9760_0_0j2
  · exact n9760_0_0j3
  · exact n9760_0_0j4
  · exact n9760_0_0j5
  · exact n9760_0_0j6
  · exact n9760_0_0j7
  · exact n9760_0_0j8
  · exact n9760_0_0j9
  · exact n9760_0_0j10
private theorem n9761_0_0j0 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t0
private theorem n9761_0_0j1 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t1
private theorem n9761_0_0j2 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t2
private theorem n9761_0_0j3 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t3
private theorem n9761_0_0j5 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t5
private theorem n9761_0_0j6 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9761_0_0v (fun _ => activeSpan136) n9761_0_0t6
private theorem n9761_0_0j7 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t7
private theorem n9761_0_0j8 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t8
private theorem n9761_0_0j9 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9761_0_0v (by simp) n9761_0_0t9
private theorem n9761_0_0j4 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9761_valid endpointValue9762_valid endpointPass9761_4
private theorem n9761_0_0j10 : SpanFeatureComponent (atomOwner ⟨9761,by decide⟩) 136 (⟨17836077,26214400,by decide,by decide⟩ : ℚ) (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9761_valid endpointValue9762_valid endpointPass9761_10
theorem atomReplay9761 : Numerics.SpanFeatureBounds (atomOwner ⟨9761,by decide⟩) (atomSpan ⟨9761,by decide⟩) (atomLeft ⟨9761,by decide⟩) (atomRight ⟨9761,by decide⟩) := by
  have hs : atomSpan ⟨9761,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9761,by decide⟩ = (⟨17836077,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9761,by decide⟩ = (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9761_0_0j0
  · exact n9761_0_0j1
  · exact n9761_0_0j2
  · exact n9761_0_0j3
  · exact n9761_0_0j4
  · exact n9761_0_0j5
  · exact n9761_0_0j6
  · exact n9761_0_0j7
  · exact n9761_0_0j8
  · exact n9761_0_0j9
  · exact n9761_0_0j10
private theorem n9762_0_0j0 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t0
private theorem n9762_0_0j1 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t1
private theorem n9762_0_0j2 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t2
private theorem n9762_0_0j3 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t3
private theorem n9762_0_0j5 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t5
private theorem n9762_0_0j6 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9762_0_0v (fun _ => activeSpan136) n9762_0_0t6
private theorem n9762_0_0j7 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t7
private theorem n9762_0_0j8 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t8
private theorem n9762_0_0j9 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9762_0_0v (by simp) n9762_0_0t9
private theorem n9762_0_0j4 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9762_valid endpointValue9763_valid endpointPass9762_4
private theorem n9762_0_0j10 : SpanFeatureComponent (atomOwner ⟨9762,by decide⟩) 136 (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9762_valid endpointValue9763_valid endpointPass9762_10
theorem atomReplay9762 : Numerics.SpanFeatureBounds (atomOwner ⟨9762,by decide⟩) (atomSpan ⟨9762,by decide⟩) (atomLeft ⟨9762,by decide⟩) (atomRight ⟨9762,by decide⟩) := by
  have hs : atomSpan ⟨9762,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9762,by decide⟩ = (⟨30820993667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9762,by decide⟩ = (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9762_0_0j0
  · exact n9762_0_0j1
  · exact n9762_0_0j2
  · exact n9762_0_0j3
  · exact n9762_0_0j4
  · exact n9762_0_0j5
  · exact n9762_0_0j6
  · exact n9762_0_0j7
  · exact n9762_0_0j8
  · exact n9762_0_0j9
  · exact n9762_0_0j10
private theorem n9763_0_0j0 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t0
private theorem n9763_0_0j1 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t1
private theorem n9763_0_0j2 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t2
private theorem n9763_0_0j3 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t3
private theorem n9763_0_0j5 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t5
private theorem n9763_0_0j6 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9763_0_0v (fun _ => activeSpan136) n9763_0_0t6
private theorem n9763_0_0j7 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t7
private theorem n9763_0_0j8 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t8
private theorem n9763_0_0j9 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9763_0_0v (by simp) n9763_0_0t9
private theorem n9763_0_0j4 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9763_valid endpointValue9764_valid endpointPass9763_4
private theorem n9763_0_0j10 : SpanFeatureComponent (atomOwner ⟨9763,by decide⟩) 136 (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9763_valid endpointValue9764_valid endpointPass9763_10
theorem atomReplay9763 : Numerics.SpanFeatureBounds (atomOwner ⟨9763,by decide⟩) (atomSpan ⟨9763,by decide⟩) (atomLeft ⟨9763,by decide⟩) (atomRight ⟨9763,by decide⟩) := by
  have hs : atomSpan ⟨9763,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9763,by decide⟩ = (⟨3852655973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9763,by decide⟩ = (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9763_0_0j0
  · exact n9763_0_0j1
  · exact n9763_0_0j2
  · exact n9763_0_0j3
  · exact n9763_0_0j4
  · exact n9763_0_0j5
  · exact n9763_0_0j6
  · exact n9763_0_0j7
  · exact n9763_0_0j8
  · exact n9763_0_0j9
  · exact n9763_0_0j10
private theorem n9764_0_0j0 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t0
private theorem n9764_0_0j1 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t1
private theorem n9764_0_0j2 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t2
private theorem n9764_0_0j3 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t3
private theorem n9764_0_0j5 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t5
private theorem n9764_0_0j6 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9764_0_0v (fun _ => activeSpan136) n9764_0_0t6
private theorem n9764_0_0j7 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t7
private theorem n9764_0_0j8 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t8
private theorem n9764_0_0j9 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9764_0_0v (by simp) n9764_0_0t9
private theorem n9764_0_0j4 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9764_valid endpointValue9765_valid endpointPass9764_4
private theorem n9764_0_0j10 : SpanFeatureComponent (atomOwner ⟨9764,by decide⟩) 136 (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) (⟨60198751,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9764_valid endpointValue9765_valid endpointPass9764_10
theorem atomReplay9764 : Numerics.SpanFeatureBounds (atomOwner ⟨9764,by decide⟩) (atomSpan ⟨9764,by decide⟩) (atomLeft ⟨9764,by decide⟩) (atomRight ⟨9764,by decide⟩) := by
  have hs : atomSpan ⟨9764,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9764,by decide⟩ = (⟨1141537163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9764,by decide⟩ = (⟨60198751,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9764_0_0j0
  · exact n9764_0_0j1
  · exact n9764_0_0j2
  · exact n9764_0_0j3
  · exact n9764_0_0j4
  · exact n9764_0_0j5
  · exact n9764_0_0j6
  · exact n9764_0_0j7
  · exact n9764_0_0j8
  · exact n9764_0_0j9
  · exact n9764_0_0j10
private theorem n9765_0_0j0 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t0
private theorem n9765_0_0j1 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t1
private theorem n9765_0_0j2 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t2
private theorem n9765_0_0j3 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t3
private theorem n9765_0_0j5 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t5
private theorem n9765_0_0j6 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9765_0_0v (fun _ => activeSpan136) n9765_0_0t6
private theorem n9765_0_0j7 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t7
private theorem n9765_0_0j8 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t8
private theorem n9765_0_0j9 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9765_0_0v (by simp) n9765_0_0t9
private theorem n9765_0_0j4 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9765_valid endpointValue9766_valid endpointPass9765_4
private theorem n9765_0_0j10 : SpanFeatureComponent (atomOwner ⟨9765,by decide⟩) 136 (⟨60198751,88473600,by decide,by decide⟩ : ℚ) (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9765_valid endpointValue9766_valid endpointPass9765_10
theorem atomReplay9765 : Numerics.SpanFeatureBounds (atomOwner ⟨9765,by decide⟩) (atomSpan ⟨9765,by decide⟩) (atomLeft ⟨9765,by decide⟩) (atomRight ⟨9765,by decide⟩) := by
  have hs : atomSpan ⟨9765,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9765,by decide⟩ = (⟨60198751,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9765,by decide⟩ = (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9765_0_0j0
  · exact n9765_0_0j1
  · exact n9765_0_0j2
  · exact n9765_0_0j3
  · exact n9765_0_0j4
  · exact n9765_0_0j5
  · exact n9765_0_0j6
  · exact n9765_0_0j7
  · exact n9765_0_0j8
  · exact n9765_0_0j9
  · exact n9765_0_0j10
private theorem n9766_0_0j0 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t0
private theorem n9766_0_0j1 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t1
private theorem n9766_0_0j2 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t2
private theorem n9766_0_0j3 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t3
private theorem n9766_0_0j5 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t5
private theorem n9766_0_0j6 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9766_0_0v (fun _ => activeSpan136) n9766_0_0t6
private theorem n9766_0_0j7 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t7
private theorem n9766_0_0j8 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t8
private theorem n9766_0_0j9 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9766_0_0v (by simp) n9766_0_0t9
private theorem n9766_0_0j4 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9766_valid endpointValue9767_valid endpointPass9766_4
private theorem n9766_0_0j10 : SpanFeatureComponent (atomOwner ⟨9766,by decide⟩) 136 (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) (⟨142695737,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9766_valid endpointValue9767_valid endpointPass9766_10
theorem atomReplay9766 : Numerics.SpanFeatureBounds (atomOwner ⟨9766,by decide⟩) (atomSpan ⟨9766,by decide⟩) (atomLeft ⟨9766,by decide⟩) (atomRight ⟨9766,by decide⟩) := by
  have hs : atomSpan ⟨9766,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9766,by decide⟩ = (⟨30822019111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9766,by decide⟩ = (⟨142695737,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9766_0_0j0
  · exact n9766_0_0j1
  · exact n9766_0_0j2
  · exact n9766_0_0j3
  · exact n9766_0_0j4
  · exact n9766_0_0j5
  · exact n9766_0_0j6
  · exact n9766_0_0j7
  · exact n9766_0_0j8
  · exact n9766_0_0j9
  · exact n9766_0_0j10
private theorem n9767_0_0j0 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t0
private theorem n9767_0_0j1 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t1
private theorem n9767_0_0j2 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t2
private theorem n9767_0_0j3 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t3
private theorem n9767_0_0j5 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t5
private theorem n9767_0_0j6 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9767_0_0v (fun _ => activeSpan136) n9767_0_0t6
private theorem n9767_0_0j7 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t7
private theorem n9767_0_0j8 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t8
private theorem n9767_0_0j9 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9767_0_0v (by simp) n9767_0_0t9
private theorem n9767_0_0j4 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9767_valid endpointValue9768_valid endpointPass9767_4
private theorem n9767_0_0j10 : SpanFeatureComponent (atomOwner ⟨9767,by decide⟩) 136 (⟨142695737,209715200,by decide,by decide⟩ : ℚ) (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9767_valid endpointValue9768_valid endpointPass9767_10
theorem atomReplay9767 : Numerics.SpanFeatureBounds (atomOwner ⟨9767,by decide⟩) (atomSpan ⟨9767,by decide⟩) (atomLeft ⟨9767,by decide⟩) (atomRight ⟨9767,by decide⟩) := by
  have hs : atomSpan ⟨9767,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9767,by decide⟩ = (⟨142695737,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9767,by decide⟩ = (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9767_0_0j0
  · exact n9767_0_0j1
  · exact n9767_0_0j2
  · exact n9767_0_0j3
  · exact n9767_0_0j4
  · exact n9767_0_0j5
  · exact n9767_0_0j6
  · exact n9767_0_0j7
  · exact n9767_0_0j8
  · exact n9767_0_0j9
  · exact n9767_0_0j10
private theorem n9768_0_0j0 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t0
private theorem n9768_0_0j1 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t1
private theorem n9768_0_0j2 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t2
private theorem n9768_0_0j3 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t3
private theorem n9768_0_0j5 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t5
private theorem n9768_0_0j6 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9768_0_0v (fun _ => activeSpan136) n9768_0_0t6
private theorem n9768_0_0j7 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t7
private theorem n9768_0_0j8 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t8
private theorem n9768_0_0j9 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9768_0_0v (by simp) n9768_0_0t9
private theorem n9768_0_0j4 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9768_valid endpointValue9769_valid endpointPass9768_4
private theorem n9768_0_0j10 : SpanFeatureComponent (atomOwner ⟨9768,by decide⟩) 136 (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) (⟨481606309,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9768_valid endpointValue9769_valid endpointPass9768_10
theorem atomReplay9768 : Numerics.SpanFeatureBounds (atomOwner ⟨9768,by decide⟩) (atomSpan ⟨9768,by decide⟩) (atomLeft ⟨9768,by decide⟩) (atomRight ⟨9768,by decide⟩) := by
  have hs : atomSpan ⟨9768,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9768,by decide⟩ = (⟨30822540749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9768,by decide⟩ = (⟨481606309,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9768_0_0j0
  · exact n9768_0_0j1
  · exact n9768_0_0j2
  · exact n9768_0_0j3
  · exact n9768_0_0j4
  · exact n9768_0_0j5
  · exact n9768_0_0j6
  · exact n9768_0_0j7
  · exact n9768_0_0j8
  · exact n9768_0_0j9
  · exact n9768_0_0j10
private theorem n9769_0_0j0 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t0
private theorem n9769_0_0j1 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t1
private theorem n9769_0_0j2 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t2
private theorem n9769_0_0j3 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t3
private theorem n9769_0_0j5 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t5
private theorem n9769_0_0j6 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9769_0_0v (fun _ => activeSpan136) n9769_0_0t6
private theorem n9769_0_0j7 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t7
private theorem n9769_0_0j8 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t8
private theorem n9769_0_0j9 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9769_0_0v (by simp) n9769_0_0t9
private theorem n9769_0_0j4 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9769_valid endpointValue9770_valid endpointPass9769_4
private theorem n9769_0_0j10 : SpanFeatureComponent (atomOwner ⟨9769,by decide⟩) 136 (⟨481606309,707788800,by decide,by decide⟩ : ℚ) (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9769_valid endpointValue9770_valid endpointPass9769_10
theorem atomReplay9769 : Numerics.SpanFeatureBounds (atomOwner ⟨9769,by decide⟩) (atomSpan ⟨9769,by decide⟩) (atomLeft ⟨9769,by decide⟩) (atomRight ⟨9769,by decide⟩) := by
  have hs : atomSpan ⟨9769,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9769,by decide⟩ = (⟨481606309,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9769,by decide⟩ = (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9769_0_0j0
  · exact n9769_0_0j1
  · exact n9769_0_0j2
  · exact n9769_0_0j3
  · exact n9769_0_0j4
  · exact n9769_0_0j5
  · exact n9769_0_0j6
  · exact n9769_0_0j7
  · exact n9769_0_0j8
  · exact n9769_0_0j9
  · exact n9769_0_0j10
private theorem n9770_0_0j0 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t0
private theorem n9770_0_0j1 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t1
private theorem n9770_0_0j2 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t2
private theorem n9770_0_0j3 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t3
private theorem n9770_0_0j5 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t5
private theorem n9770_0_0j6 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9770_0_0v (fun _ => activeSpan136) n9770_0_0t6
private theorem n9770_0_0j7 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t7
private theorem n9770_0_0j8 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t8
private theorem n9770_0_0j9 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9770_0_0v (by simp) n9770_0_0t9
private theorem n9770_0_0j4 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9770_valid endpointValue9771_valid endpointPass9770_4
private theorem n9770_0_0j10 : SpanFeatureComponent (atomOwner ⟨9770,by decide⟩) 136 (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9770_valid endpointValue9771_valid endpointPass9770_10
theorem atomReplay9770 : Numerics.SpanFeatureBounds (atomOwner ⟨9770,by decide⟩) (atomSpan ⟨9770,by decide⟩) (atomLeft ⟨9770,by decide⟩) (atomRight ⟨9770,by decide⟩) := by
  have hs : atomSpan ⟨9770,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9770,by decide⟩ = (⟨1141595121,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9770,by decide⟩ = (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9770_0_0j0
  · exact n9770_0_0j1
  · exact n9770_0_0j2
  · exact n9770_0_0j3
  · exact n9770_0_0j4
  · exact n9770_0_0j5
  · exact n9770_0_0j6
  · exact n9770_0_0j7
  · exact n9770_0_0j8
  · exact n9770_0_0j9
  · exact n9770_0_0j10
private theorem n9771_0_0j0 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t0
private theorem n9771_0_0j1 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t1
private theorem n9771_0_0j2 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t2
private theorem n9771_0_0j3 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t3
private theorem n9771_0_0j5 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t5
private theorem n9771_0_0j6 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9771_0_0v (fun _ => activeSpan136) n9771_0_0t6
private theorem n9771_0_0j7 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t7
private theorem n9771_0_0j8 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t8
private theorem n9771_0_0j9 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9771_0_0v (by simp) n9771_0_0t9
private theorem n9771_0_0j4 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9771_valid endpointValue9772_valid endpointPass9771_4
private theorem n9771_0_0j10 : SpanFeatureComponent (atomOwner ⟨9771,by decide⟩) 136 (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9771_valid endpointValue9772_valid endpointPass9771_10
theorem atomReplay9771 : Numerics.SpanFeatureBounds (atomOwner ⟨9771,by decide⟩) (atomSpan ⟨9771,by decide⟩) (atomLeft ⟨9771,by decide⟩) (atomRight ⟨9771,by decide⟩) := by
  have hs : atomSpan ⟨9771,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9771,by decide⟩ = (⟨3852916777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9771,by decide⟩ = (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9771_0_0j0
  · exact n9771_0_0j1
  · exact n9771_0_0j2
  · exact n9771_0_0j3
  · exact n9771_0_0j4
  · exact n9771_0_0j5
  · exact n9771_0_0j6
  · exact n9771_0_0j7
  · exact n9771_0_0j8
  · exact n9771_0_0j9
  · exact n9771_0_0j10
private theorem n9772_0_0j0 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t0
private theorem n9772_0_0j1 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t1
private theorem n9772_0_0j2 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t2
private theorem n9772_0_0j3 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t3
private theorem n9772_0_0j5 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t5
private theorem n9772_0_0j6 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9772_0_0v (fun _ => activeSpan136) n9772_0_0t6
private theorem n9772_0_0j7 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t7
private theorem n9772_0_0j8 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t8
private theorem n9772_0_0j9 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9772_0_0v (by simp) n9772_0_0t9
private theorem n9772_0_0j4 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9772_valid endpointValue9773_valid endpointPass9772_4
private theorem n9772_0_0j10 : SpanFeatureComponent (atomOwner ⟨9772,by decide⟩) 136 (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) (⟨278717,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9772_valid endpointValue9773_valid endpointPass9772_10
theorem atomReplay9772 : Numerics.SpanFeatureBounds (atomOwner ⟨9772,by decide⟩) (atomSpan ⟨9772,by decide⟩) (atomLeft ⟨9772,by decide⟩) (atomRight ⟨9772,by decide⟩) := by
  have hs : atomSpan ⟨9772,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9772,by decide⟩ = (⟨30823601617,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9772,by decide⟩ = (⟨278717,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9772_0_0j0
  · exact n9772_0_0j1
  · exact n9772_0_0j2
  · exact n9772_0_0j3
  · exact n9772_0_0j4
  · exact n9772_0_0j5
  · exact n9772_0_0j6
  · exact n9772_0_0j7
  · exact n9772_0_0j8
  · exact n9772_0_0j9
  · exact n9772_0_0j10
private theorem n9773_0_0j0 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t0
private theorem n9773_0_0j1 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t1
private theorem n9773_0_0j2 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t2
private theorem n9773_0_0j3 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t3
private theorem n9773_0_0j5 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t5
private theorem n9773_0_0j6 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9773_0_0v (fun _ => activeSpan136) n9773_0_0t6
private theorem n9773_0_0j7 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t7
private theorem n9773_0_0j8 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t8
private theorem n9773_0_0j9 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9773_0_0v (by simp) n9773_0_0t9
private theorem n9773_0_0j4 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9773_valid endpointValue9774_valid endpointPass9773_4
private theorem n9773_0_0j10 : SpanFeatureComponent (atomOwner ⟨9773,by decide⟩) 136 (⟨278717,409600,by decide,by decide⟩ : ℚ) (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9773_valid endpointValue9774_valid endpointPass9773_10
theorem atomReplay9773 : Numerics.SpanFeatureBounds (atomOwner ⟨9773,by decide⟩) (atomSpan ⟨9773,by decide⟩) (atomLeft ⟨9773,by decide⟩) (atomRight ⟨9773,by decide⟩) := by
  have hs : atomSpan ⟨9773,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9773,by decide⟩ = (⟨278717,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9773,by decide⟩ = (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9773_0_0j0
  · exact n9773_0_0j1
  · exact n9773_0_0j2
  · exact n9773_0_0j3
  · exact n9773_0_0j4
  · exact n9773_0_0j5
  · exact n9773_0_0j6
  · exact n9773_0_0j7
  · exact n9773_0_0j8
  · exact n9773_0_0j9
  · exact n9773_0_0j10
private theorem n9774_0_0j0 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t0
private theorem n9774_0_0j1 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t1
private theorem n9774_0_0j2 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t2
private theorem n9774_0_0j3 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t3
private theorem n9774_0_0j5 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t5
private theorem n9774_0_0j6 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9774_0_0v (fun _ => activeSpan136) n9774_0_0t6
private theorem n9774_0_0j7 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t7
private theorem n9774_0_0j8 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t8
private theorem n9774_0_0j9 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9774_0_0v (by simp) n9774_0_0t9
private theorem n9774_0_0j4 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9774_valid endpointValue9775_valid endpointPass9774_4
private theorem n9774_0_0j10 : SpanFeatureComponent (atomOwner ⟨9774,by decide⟩) 136 (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9774_valid endpointValue9775_valid endpointPass9774_10
theorem atomReplay9774 : Numerics.SpanFeatureBounds (atomOwner ⟨9774,by decide⟩) (atomSpan ⟨9774,by decide⟩) (atomLeft ⟨9774,by decide⟩) (atomRight ⟨9774,by decide⟩) := by
  have hs : atomSpan ⟨9774,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9774,by decide⟩ = (⟨30824140751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9774,by decide⟩ = (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9774_0_0j0
  · exact n9774_0_0j1
  · exact n9774_0_0j2
  · exact n9774_0_0j3
  · exact n9774_0_0j4
  · exact n9774_0_0j5
  · exact n9774_0_0j6
  · exact n9774_0_0j7
  · exact n9774_0_0j8
  · exact n9774_0_0j9
  · exact n9774_0_0j10
private theorem n9775_0_0j0 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t0
private theorem n9775_0_0j1 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t1
private theorem n9775_0_0j2 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t2
private theorem n9775_0_0j3 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t3
private theorem n9775_0_0j5 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t5
private theorem n9775_0_0j6 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9775_0_0v (fun _ => activeSpan136) n9775_0_0t6
private theorem n9775_0_0j7 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t7
private theorem n9775_0_0j8 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t8
private theorem n9775_0_0j9 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9775_0_0v (by simp) n9775_0_0t9
private theorem n9775_0_0j4 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9775_valid endpointValue9776_valid endpointPass9775_4
private theorem n9775_0_0j10 : SpanFeatureComponent (atomOwner ⟨9775,by decide⟩) 136 (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9775_valid endpointValue9776_valid endpointPass9775_10
theorem atomReplay9775 : Numerics.SpanFeatureBounds (atomOwner ⟨9775,by decide⟩) (atomSpan ⟨9775,by decide⟩) (atomLeft ⟨9775,by decide⟩) (atomRight ⟨9775,by decide⟩) := by
  have hs : atomSpan ⟨9775,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9775,by decide⟩ = (⟨3853051559,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9775,by decide⟩ = (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9775_0_0j0
  · exact n9775_0_0j1
  · exact n9775_0_0j2
  · exact n9775_0_0j3
  · exact n9775_0_0j4
  · exact n9775_0_0j5
  · exact n9775_0_0j6
  · exact n9775_0_0j7
  · exact n9775_0_0j8
  · exact n9775_0_0j9
  · exact n9775_0_0j10
private theorem n9776_0_0j0 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t0
private theorem n9776_0_0j1 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t1
private theorem n9776_0_0j2 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t2
private theorem n9776_0_0j3 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t3
private theorem n9776_0_0j5 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t5
private theorem n9776_0_0j6 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9776_0_0v (fun _ => activeSpan136) n9776_0_0t6
private theorem n9776_0_0j7 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t7
private theorem n9776_0_0j8 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t8
private theorem n9776_0_0j9 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9776_0_0v (by simp) n9776_0_0t9
private theorem n9776_0_0j4 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9776_valid endpointValue9777_valid endpointPass9776_4
private theorem n9776_0_0j10 : SpanFeatureComponent (atomOwner ⟨9776,by decide⟩) 136 (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) (⟨481640003,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9776_valid endpointValue9777_valid endpointPass9776_10
theorem atomReplay9776 : Numerics.SpanFeatureBounds (atomOwner ⟨9776,by decide⟩) (atomSpan ⟨9776,by decide⟩) (atomLeft ⟨9776,by decide⟩) (atomRight ⟨9776,by decide⟩) := by
  have hs : atomSpan ⟨9776,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9776,by decide⟩ = (⟨1141655023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9776,by decide⟩ = (⟨481640003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9776_0_0j0
  · exact n9776_0_0j1
  · exact n9776_0_0j2
  · exact n9776_0_0j3
  · exact n9776_0_0j4
  · exact n9776_0_0j5
  · exact n9776_0_0j6
  · exact n9776_0_0j7
  · exact n9776_0_0j8
  · exact n9776_0_0j9
  · exact n9776_0_0j10
private theorem n9777_0_0j0 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t0
private theorem n9777_0_0j1 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t1
private theorem n9777_0_0j2 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t2
private theorem n9777_0_0j3 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t3
private theorem n9777_0_0j5 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t5
private theorem n9777_0_0j6 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9777_0_0v (fun _ => activeSpan136) n9777_0_0t6
private theorem n9777_0_0j7 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t7
private theorem n9777_0_0j8 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t8
private theorem n9777_0_0j9 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9777_0_0v (by simp) n9777_0_0t9
private theorem n9777_0_0j4 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9777_valid endpointValue9778_valid endpointPass9777_4
private theorem n9777_0_0j10 : SpanFeatureComponent (atomOwner ⟨9777,by decide⟩) 136 (⟨481640003,707788800,by decide,by decide⟩ : ℚ) (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9777_valid endpointValue9778_valid endpointPass9777_10
theorem atomReplay9777 : Numerics.SpanFeatureBounds (atomOwner ⟨9777,by decide⟩) (atomSpan ⟨9777,by decide⟩) (atomLeft ⟨9777,by decide⟩) (atomRight ⟨9777,by decide⟩) := by
  have hs : atomSpan ⟨9777,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9777,by decide⟩ = (⟨481640003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9777,by decide⟩ = (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9777_0_0j0
  · exact n9777_0_0j1
  · exact n9777_0_0j2
  · exact n9777_0_0j3
  · exact n9777_0_0j4
  · exact n9777_0_0j5
  · exact n9777_0_0j6
  · exact n9777_0_0j7
  · exact n9777_0_0j8
  · exact n9777_0_0j9
  · exact n9777_0_0j10
private theorem n9778_0_0j0 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t0
private theorem n9778_0_0j1 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t1
private theorem n9778_0_0j2 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t2
private theorem n9778_0_0j3 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t3
private theorem n9778_0_0j5 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t5
private theorem n9778_0_0j6 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9778_0_0v (fun _ => activeSpan136) n9778_0_0t6
private theorem n9778_0_0j7 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t7
private theorem n9778_0_0j8 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t8
private theorem n9778_0_0j9 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9778_0_0v (by simp) n9778_0_0t9
private theorem n9778_0_0j4 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9778_valid endpointValue9779_valid endpointPass9778_4
private theorem n9778_0_0j10 : SpanFeatureComponent (atomOwner ⟨9778,by decide⟩) 136 (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) (⟨142710711,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9778_valid endpointValue9779_valid endpointPass9778_10
theorem atomReplay9778 : Numerics.SpanFeatureBounds (atomOwner ⟨9778,by decide⟩) (atomSpan ⟨9778,by decide⟩) (atomLeft ⟨9778,by decide⟩) (atomRight ⟨9778,by decide⟩) := by
  have hs : atomSpan ⟨9778,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9778,by decide⟩ = (⟨30825236179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9778,by decide⟩ = (⟨142710711,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9778_0_0j0
  · exact n9778_0_0j1
  · exact n9778_0_0j2
  · exact n9778_0_0j3
  · exact n9778_0_0j4
  · exact n9778_0_0j5
  · exact n9778_0_0j6
  · exact n9778_0_0j7
  · exact n9778_0_0j8
  · exact n9778_0_0j9
  · exact n9778_0_0j10
private theorem n9779_0_0j0 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t0
private theorem n9779_0_0j1 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t1
private theorem n9779_0_0j2 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t2
private theorem n9779_0_0j3 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t3
private theorem n9779_0_0j5 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t5
private theorem n9779_0_0j6 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9779_0_0v (fun _ => activeSpan136) n9779_0_0t6
private theorem n9779_0_0j7 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t7
private theorem n9779_0_0j8 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t8
private theorem n9779_0_0j9 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9779_0_0v (by simp) n9779_0_0t9
private theorem n9779_0_0j4 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9779_valid endpointValue9780_valid endpointPass9779_4
private theorem n9779_0_0j10 : SpanFeatureComponent (atomOwner ⟨9779,by decide⟩) 136 (⟨142710711,209715200,by decide,by decide⟩ : ℚ) (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9779_valid endpointValue9780_valid endpointPass9779_10
theorem atomReplay9779 : Numerics.SpanFeatureBounds (atomOwner ⟨9779,by decide⟩) (atomSpan ⟨9779,by decide⟩) (atomLeft ⟨9779,by decide⟩) (atomRight ⟨9779,by decide⟩) := by
  have hs : atomSpan ⟨9779,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9779,by decide⟩ = (⟨142710711,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9779,by decide⟩ = (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9779_0_0j0
  · exact n9779_0_0j1
  · exact n9779_0_0j2
  · exact n9779_0_0j3
  · exact n9779_0_0j4
  · exact n9779_0_0j5
  · exact n9779_0_0j6
  · exact n9779_0_0j7
  · exact n9779_0_0j8
  · exact n9779_0_0j9
  · exact n9779_0_0j10
private theorem n9780_0_0j0 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t0
private theorem n9780_0_0j1 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t1
private theorem n9780_0_0j2 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t2
private theorem n9780_0_0j3 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t3
private theorem n9780_0_0j5 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t5
private theorem n9780_0_0j6 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9780_0_0v (fun _ => activeSpan136) n9780_0_0t6
private theorem n9780_0_0j7 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t7
private theorem n9780_0_0j8 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t8
private theorem n9780_0_0j9 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9780_0_0v (by simp) n9780_0_0t9
private theorem n9780_0_0j4 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9780_valid endpointValue9781_valid endpointPass9780_4
private theorem n9780_0_0j10 : SpanFeatureComponent (atomOwner ⟨9780,by decide⟩) 136 (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) (⟨60207173,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9780_valid endpointValue9781_valid endpointPass9780_10
theorem atomReplay9780 : Numerics.SpanFeatureBounds (atomOwner ⟨9780,by decide⟩) (atomSpan ⟨9780,by decide⟩) (atomLeft ⟨9780,by decide⟩) (atomRight ⟨9780,by decide⟩) := by
  have hs : atomSpan ⟨9780,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9780,by decide⟩ = (⟨30825792377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9780,by decide⟩ = (⟨60207173,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9780_0_0j0
  · exact n9780_0_0j1
  · exact n9780_0_0j2
  · exact n9780_0_0j3
  · exact n9780_0_0j4
  · exact n9780_0_0j5
  · exact n9780_0_0j6
  · exact n9780_0_0j7
  · exact n9780_0_0j8
  · exact n9780_0_0j9
  · exact n9780_0_0j10
private theorem n9781_0_0j0 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t0
private theorem n9781_0_0j1 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t1
private theorem n9781_0_0j2 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t2
private theorem n9781_0_0j3 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t3
private theorem n9781_0_0j5 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t5
private theorem n9781_0_0j6 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9781_0_0v (fun _ => activeSpan136) n9781_0_0t6
private theorem n9781_0_0j7 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t7
private theorem n9781_0_0j8 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t8
private theorem n9781_0_0j9 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9781_0_0v (by simp) n9781_0_0t9
private theorem n9781_0_0j4 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9781_valid endpointValue9782_valid endpointPass9781_4
private theorem n9781_0_0j10 : SpanFeatureComponent (atomOwner ⟨9781,by decide⟩) 136 (⟨60207173,88473600,by decide,by decide⟩ : ℚ) (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9781_valid endpointValue9782_valid endpointPass9781_10
theorem atomReplay9781 : Numerics.SpanFeatureBounds (atomOwner ⟨9781,by decide⟩) (atomSpan ⟨9781,by decide⟩) (atomLeft ⟨9781,by decide⟩) (atomRight ⟨9781,by decide⟩) := by
  have hs : atomSpan ⟨9781,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9781,by decide⟩ = (⟨60207173,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9781,by decide⟩ = (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9781_0_0j0
  · exact n9781_0_0j1
  · exact n9781_0_0j2
  · exact n9781_0_0j3
  · exact n9781_0_0j4
  · exact n9781_0_0j5
  · exact n9781_0_0j6
  · exact n9781_0_0j7
  · exact n9781_0_0j8
  · exact n9781_0_0j9
  · exact n9781_0_0j10
private theorem n9782_0_0j0 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t0
private theorem n9782_0_0j1 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t1
private theorem n9782_0_0j2 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t2
private theorem n9782_0_0j3 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t3
private theorem n9782_0_0j5 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t5
private theorem n9782_0_0j6 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9782_0_0v (fun _ => activeSpan136) n9782_0_0t6
private theorem n9782_0_0j7 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t7
private theorem n9782_0_0j8 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t8
private theorem n9782_0_0j9 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9782_0_0v (by simp) n9782_0_0t9
private theorem n9782_0_0j4 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9782_valid endpointValue9783_valid endpointPass9782_4
private theorem n9782_0_0j10 : SpanFeatureComponent (atomOwner ⟨9782,by decide⟩) 136 (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9782_valid endpointValue9783_valid endpointPass9782_10
theorem atomReplay9782 : Numerics.SpanFeatureBounds (atomOwner ⟨9782,by decide⟩) (atomSpan ⟨9782,by decide⟩) (atomLeft ⟨9782,by decide⟩) (atomRight ⟨9782,by decide⟩) := by
  have hs : atomSpan ⟨9782,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9782,by decide⟩ = (⟨1141716821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9782,by decide⟩ = (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9782_0_0j0
  · exact n9782_0_0j1
  · exact n9782_0_0j2
  · exact n9782_0_0j3
  · exact n9782_0_0j4
  · exact n9782_0_0j5
  · exact n9782_0_0j6
  · exact n9782_0_0j7
  · exact n9782_0_0j8
  · exact n9782_0_0j9
  · exact n9782_0_0j10
private theorem n9783_0_0j0 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t0
private theorem n9783_0_0j1 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t1
private theorem n9783_0_0j2 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t2
private theorem n9783_0_0j3 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t3
private theorem n9783_0_0j5 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t5
private theorem n9783_0_0j6 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9783_0_0v (fun _ => activeSpan136) n9783_0_0t6
private theorem n9783_0_0j7 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t7
private theorem n9783_0_0j8 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t8
private theorem n9783_0_0j9 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9783_0_0v (by simp) n9783_0_0t9
private theorem n9783_0_0j4 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9783_valid endpointValue9784_valid endpointPass9783_4
private theorem n9783_0_0j10 : SpanFeatureComponent (atomOwner ⟨9783,by decide⟩) 136 (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9783_valid endpointValue9784_valid endpointPass9783_10
theorem atomReplay9783 : Numerics.SpanFeatureBounds (atomOwner ⟨9783,by decide⟩) (atomSpan ⟨9783,by decide⟩) (atomLeft ⟨9783,by decide⟩) (atomRight ⟨9783,by decide⟩) := by
  have hs : atomSpan ⟨9783,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9783,by decide⟩ = (⟨3853329643,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9783,by decide⟩ = (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9783_0_0j0
  · exact n9783_0_0j1
  · exact n9783_0_0j2
  · exact n9783_0_0j3
  · exact n9783_0_0j4
  · exact n9783_0_0j5
  · exact n9783_0_0j6
  · exact n9783_0_0j7
  · exact n9783_0_0j8
  · exact n9783_0_0j9
  · exact n9783_0_0j10
private theorem n9784_0_0j0 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t0
private theorem n9784_0_0j1 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t1
private theorem n9784_0_0j2 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t2
private theorem n9784_0_0j3 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t3
private theorem n9784_0_0j5 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t5
private theorem n9784_0_0j6 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9784_0_0v (fun _ => activeSpan136) n9784_0_0t6
private theorem n9784_0_0j7 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t7
private theorem n9784_0_0j8 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t8
private theorem n9784_0_0j9 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9784_0_0v (by simp) n9784_0_0t9
private theorem n9784_0_0j4 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9784_valid endpointValue9785_valid endpointPass9784_4
private theorem n9784_0_0j10 : SpanFeatureComponent (atomOwner ⟨9784,by decide⟩) 136 (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) (⟨17839819,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9784_valid endpointValue9785_valid endpointPass9784_10
theorem atomReplay9784 : Numerics.SpanFeatureBounds (atomOwner ⟨9784,by decide⟩) (atomSpan ⟨9784,by decide⟩) (atomLeft ⟨9784,by decide⟩) (atomRight ⟨9784,by decide⟩) := by
  have hs : atomSpan ⟨9784,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9784,by decide⟩ = (⟨30826921501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9784,by decide⟩ = (⟨17839819,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9784_0_0j0
  · exact n9784_0_0j1
  · exact n9784_0_0j2
  · exact n9784_0_0j3
  · exact n9784_0_0j4
  · exact n9784_0_0j5
  · exact n9784_0_0j6
  · exact n9784_0_0j7
  · exact n9784_0_0j8
  · exact n9784_0_0j9
  · exact n9784_0_0j10
private theorem n9785_0_0j0 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t0
private theorem n9785_0_0j1 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t1
private theorem n9785_0_0j2 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t2
private theorem n9785_0_0j3 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t3
private theorem n9785_0_0j5 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t5
private theorem n9785_0_0j6 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9785_0_0v (fun _ => activeSpan136) n9785_0_0t6
private theorem n9785_0_0j7 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t7
private theorem n9785_0_0j8 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t8
private theorem n9785_0_0j9 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9785_0_0v (by simp) n9785_0_0t9
private theorem n9785_0_0j4 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9785_valid endpointValue9786_valid endpointPass9785_4
private theorem n9785_0_0j10 : SpanFeatureComponent (atomOwner ⟨9785,by decide⟩) 136 (⟨17839819,26214400,by decide,by decide⟩ : ℚ) (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9785_valid endpointValue9786_valid endpointPass9785_10
theorem atomReplay9785 : Numerics.SpanFeatureBounds (atomOwner ⟨9785,by decide⟩) (atomSpan ⟨9785,by decide⟩) (atomLeft ⟨9785,by decide⟩) (atomRight ⟨9785,by decide⟩) := by
  have hs : atomSpan ⟨9785,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9785,by decide⟩ = (⟨17839819,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9785,by decide⟩ = (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9785_0_0j0
  · exact n9785_0_0j1
  · exact n9785_0_0j2
  · exact n9785_0_0j3
  · exact n9785_0_0j4
  · exact n9785_0_0j5
  · exact n9785_0_0j6
  · exact n9785_0_0j7
  · exact n9785_0_0j8
  · exact n9785_0_0j9
  · exact n9785_0_0j10
private theorem n9786_0_0j0 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t0
private theorem n9786_0_0j1 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t1
private theorem n9786_0_0j2 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t2
private theorem n9786_0_0j3 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t3
private theorem n9786_0_0j5 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t5
private theorem n9786_0_0j6 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9786_0_0v (fun _ => activeSpan136) n9786_0_0t6
private theorem n9786_0_0j7 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t7
private theorem n9786_0_0j8 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t8
private theorem n9786_0_0j9 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9786_0_0v (by simp) n9786_0_0t9
private theorem n9786_0_0j4 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9786_valid endpointValue9787_valid endpointPass9786_4
private theorem n9786_0_0j10 : SpanFeatureComponent (atomOwner ⟨9786,by decide⟩) 136 (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9786_valid endpointValue9787_valid endpointPass9786_10
theorem atomReplay9786 : Numerics.SpanFeatureBounds (atomOwner ⟨9786,by decide⟩) (atomSpan ⟨9786,by decide⟩) (atomLeft ⟨9786,by decide⟩) (atomRight ⟨9786,by decide⟩) := by
  have hs : atomSpan ⟨9786,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9786,by decide⟩ = (⟨30827494331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9786,by decide⟩ = (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9786_0_0j0
  · exact n9786_0_0j1
  · exact n9786_0_0j2
  · exact n9786_0_0j3
  · exact n9786_0_0j4
  · exact n9786_0_0j5
  · exact n9786_0_0j6
  · exact n9786_0_0j7
  · exact n9786_0_0j8
  · exact n9786_0_0j9
  · exact n9786_0_0j10
private theorem n9787_0_0j0 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t0
private theorem n9787_0_0j1 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t1
private theorem n9787_0_0j2 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t2
private theorem n9787_0_0j3 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t3
private theorem n9787_0_0j5 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t5
private theorem n9787_0_0j6 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9787_0_0v (fun _ => activeSpan136) n9787_0_0t6
private theorem n9787_0_0j7 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t7
private theorem n9787_0_0j8 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t8
private theorem n9787_0_0j9 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9787_0_0v (by simp) n9787_0_0t9
private theorem n9787_0_0j4 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9787_valid endpointValue9788_valid endpointPass9787_4
private theorem n9787_0_0j10 : SpanFeatureComponent (atomOwner ⟨9787,by decide⟩) 136 (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9787_valid endpointValue9788_valid endpointPass9787_10
theorem atomReplay9787 : Numerics.SpanFeatureBounds (atomOwner ⟨9787,by decide⟩) (atomSpan ⟨9787,by decide⟩) (atomLeft ⟨9787,by decide⟩) (atomRight ⟨9787,by decide⟩) := by
  have hs : atomSpan ⟨9787,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9787,by decide⟩ = (⟨3853472849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9787,by decide⟩ = (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9787_0_0j0
  · exact n9787_0_0j1
  · exact n9787_0_0j2
  · exact n9787_0_0j3
  · exact n9787_0_0j4
  · exact n9787_0_0j5
  · exact n9787_0_0j6
  · exact n9787_0_0j7
  · exact n9787_0_0j8
  · exact n9787_0_0j9
  · exact n9787_0_0j10
private theorem n9788_0_0j0 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t0
private theorem n9788_0_0j1 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t1
private theorem n9788_0_0j2 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t2
private theorem n9788_0_0j3 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t3
private theorem n9788_0_0j5 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t5
private theorem n9788_0_0j6 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9788_0_0v (fun _ => activeSpan136) n9788_0_0t6
private theorem n9788_0_0j7 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t7
private theorem n9788_0_0j8 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t8
private theorem n9788_0_0j9 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9788_0_0v (by simp) n9788_0_0t9
private theorem n9788_0_0j4 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9788_valid endpointValue9789_valid endpointPass9788_4
private theorem n9788_0_0j10 : SpanFeatureComponent (atomOwner ⟨9788,by decide⟩) 136 (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) (⟨940807,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9788_valid endpointValue9789_valid endpointPass9788_10
theorem atomReplay9788 : Numerics.SpanFeatureBounds (atomOwner ⟨9788,by decide⟩) (atomSpan ⟨9788,by decide⟩) (atomLeft ⟨9788,by decide⟩) (atomRight ⟨9788,by decide⟩) := by
  have hs : atomSpan ⟨9788,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9788,by decide⟩ = (⟨1141780467,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9788,by decide⟩ = (⟨940807,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9788_0_0j0
  · exact n9788_0_0j1
  · exact n9788_0_0j2
  · exact n9788_0_0j3
  · exact n9788_0_0j4
  · exact n9788_0_0j5
  · exact n9788_0_0j6
  · exact n9788_0_0j7
  · exact n9788_0_0j8
  · exact n9788_0_0j9
  · exact n9788_0_0j10
private theorem n9789_0_0j0 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t0
private theorem n9789_0_0j1 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t1
private theorem n9789_0_0j2 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t2
private theorem n9789_0_0j3 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t3
private theorem n9789_0_0j5 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t5
private theorem n9789_0_0j6 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9789_0_0v (fun _ => activeSpan136) n9789_0_0t6
private theorem n9789_0_0j7 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t7
private theorem n9789_0_0j8 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t8
private theorem n9789_0_0j9 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9789_0_0v (by simp) n9789_0_0t9
private theorem n9789_0_0j4 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9789_valid endpointValue9790_valid endpointPass9789_4
private theorem n9789_0_0j10 : SpanFeatureComponent (atomOwner ⟨9789,by decide⟩) 136 (⟨940807,1382400,by decide,by decide⟩ : ℚ) (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9789_valid endpointValue9790_valid endpointPass9789_10
theorem atomReplay9789 : Numerics.SpanFeatureBounds (atomOwner ⟨9789,by decide⟩) (atomSpan ⟨9789,by decide⟩) (atomLeft ⟨9789,by decide⟩) (atomRight ⟨9789,by decide⟩) := by
  have hs : atomSpan ⟨9789,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9789,by decide⟩ = (⟨940807,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9789,by decide⟩ = (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9789_0_0j0
  · exact n9789_0_0j1
  · exact n9789_0_0j2
  · exact n9789_0_0j3
  · exact n9789_0_0j4
  · exact n9789_0_0j5
  · exact n9789_0_0j6
  · exact n9789_0_0j7
  · exact n9789_0_0j8
  · exact n9789_0_0j9
  · exact n9789_0_0j10
private theorem n9790_0_0j0 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t0
private theorem n9790_0_0j1 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t1
private theorem n9790_0_0j2 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t2
private theorem n9790_0_0j3 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t3
private theorem n9790_0_0j5 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t5
private theorem n9790_0_0j6 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9790_0_0v (fun _ => activeSpan136) n9790_0_0t6
private theorem n9790_0_0j7 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t7
private theorem n9790_0_0j8 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t8
private theorem n9790_0_0j9 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9790_0_0v (by simp) n9790_0_0t9
private theorem n9790_0_0j4 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9790_valid endpointValue9791_valid endpointPass9790_4
private theorem n9790_0_0j10 : SpanFeatureComponent (atomOwner ⟨9790,by decide⟩) 136 (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) (⟨142726621,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9790_valid endpointValue9791_valid endpointPass9790_10
theorem atomReplay9790 : Numerics.SpanFeatureBounds (atomOwner ⟨9790,by decide⟩) (atomSpan ⟨9790,by decide⟩) (atomLeft ⟨9790,by decide⟩) (atomRight ⟨9790,by decide⟩) := by
  have hs : atomSpan ⟨9790,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9790,by decide⟩ = (⟨30828656287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9790,by decide⟩ = (⟨142726621,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9790_0_0j0
  · exact n9790_0_0j1
  · exact n9790_0_0j2
  · exact n9790_0_0j3
  · exact n9790_0_0j4
  · exact n9790_0_0j5
  · exact n9790_0_0j6
  · exact n9790_0_0j7
  · exact n9790_0_0j8
  · exact n9790_0_0j9
  · exact n9790_0_0j10
private theorem n9791_0_0j0 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t0
private theorem n9791_0_0j1 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t1
private theorem n9791_0_0j2 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t2
private theorem n9791_0_0j3 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t3
private theorem n9791_0_0j5 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t5
private theorem n9791_0_0j6 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9791_0_0v (fun _ => activeSpan136) n9791_0_0t6
private theorem n9791_0_0j7 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t7
private theorem n9791_0_0j8 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t8
private theorem n9791_0_0j9 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9791_0_0v (by simp) n9791_0_0t9
private theorem n9791_0_0j4 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9791_valid endpointValue9792_valid endpointPass9791_4
private theorem n9791_0_0j10 : SpanFeatureComponent (atomOwner ⟨9791,by decide⟩) 136 (⟨142726621,209715200,by decide,by decide⟩ : ℚ) (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9791_valid endpointValue9792_valid endpointPass9791_10
theorem atomReplay9791 : Numerics.SpanFeatureBounds (atomOwner ⟨9791,by decide⟩) (atomSpan ⟨9791,by decide⟩) (atomLeft ⟨9791,by decide⟩) (atomRight ⟨9791,by decide⟩) := by
  have hs : atomSpan ⟨9791,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9791,by decide⟩ = (⟨142726621,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9791,by decide⟩ = (⟨30829245317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9791_0_0j0
  · exact n9791_0_0j1
  · exact n9791_0_0j2
  · exact n9791_0_0j3
  · exact n9791_0_0j4
  · exact n9791_0_0j5
  · exact n9791_0_0j6
  · exact n9791_0_0j7
  · exact n9791_0_0j8
  · exact n9791_0_0j9
  · exact n9791_0_0j10

theorem replayPart305 : CoversIndices AtomReplayed 9760 9792 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9760 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9760
  · intro h
    exact atomReplay9761
  · intro h
    exact atomReplay9762
  · intro h
    exact atomReplay9763
  · intro h
    exact atomReplay9764
  · intro h
    exact atomReplay9765
  · intro h
    exact atomReplay9766
  · intro h
    exact atomReplay9767
  · intro h
    exact atomReplay9768
  · intro h
    exact atomReplay9769
  · intro h
    exact atomReplay9770
  · intro h
    exact atomReplay9771
  · intro h
    exact atomReplay9772
  · intro h
    exact atomReplay9773
  · intro h
    exact atomReplay9774
  · intro h
    exact atomReplay9775
  · intro h
    exact atomReplay9776
  · intro h
    exact atomReplay9777
  · intro h
    exact atomReplay9778
  · intro h
    exact atomReplay9779
  · intro h
    exact atomReplay9780
  · intro h
    exact atomReplay9781
  · intro h
    exact atomReplay9782
  · intro h
    exact atomReplay9783
  · intro h
    exact atomReplay9784
  · intro h
    exact atomReplay9785
  · intro h
    exact atomReplay9786
  · intro h
    exact atomReplay9787
  · intro h
    exact atomReplay9788
  · intro h
    exact atomReplay9789
  · intro h
    exact atomReplay9790
  · intro h
    exact atomReplay9791
end Frankl.CertificateFeature
