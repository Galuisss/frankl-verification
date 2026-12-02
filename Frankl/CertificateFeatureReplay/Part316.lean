import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part316
import Frankl.CertificateFeatureReplay.Part314
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10112_0_0j0 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t0
private theorem n10112_0_0j1 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t1
private theorem n10112_0_0j2 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t2
private theorem n10112_0_0j3 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t3
private theorem n10112_0_0j5 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t5
private theorem n10112_0_0j6 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10112_0_0v (fun _ => activeSpan136) n10112_0_0t6
private theorem n10112_0_0j7 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t7
private theorem n10112_0_0j8 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t8
private theorem n10112_0_0j9 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10112_0_0v (by simp) n10112_0_0t9
private theorem n10112_0_0j4 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10112_valid endpointValue10113_valid endpointPass10112_4
private theorem n10112_0_0j10 : SpanFeatureComponent (atomOwner ⟨10112,by decide⟩) 136 (⟨483990661,707788800,by decide,by decide⟩ : ℚ) (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10112_valid endpointValue10113_valid endpointPass10112_10
theorem atomReplay10112 : Numerics.SpanFeatureBounds (atomOwner ⟨10112,by decide⟩) (atomSpan ⟨10112,by decide⟩) (atomLeft ⟨10112,by decide⟩) (atomRight ⟨10112,by decide⟩) := by
  have hs : atomSpan ⟨10112,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10112,by decide⟩ = (⟨483990661,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10112,by decide⟩ = (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10112_0_0j0
  · exact n10112_0_0j1
  · exact n10112_0_0j2
  · exact n10112_0_0j3
  · exact n10112_0_0j4
  · exact n10112_0_0j5
  · exact n10112_0_0j6
  · exact n10112_0_0j7
  · exact n10112_0_0j8
  · exact n10112_0_0j9
  · exact n10112_0_0j10
private theorem n10113_0_0j0 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t0
private theorem n10113_0_0j1 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t1
private theorem n10113_0_0j2 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t2
private theorem n10113_0_0j3 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t3
private theorem n10113_0_0j5 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t5
private theorem n10113_0_0j6 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10113_0_0v (fun _ => activeSpan136) n10113_0_0t6
private theorem n10113_0_0j7 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t7
private theorem n10113_0_0j8 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t8
private theorem n10113_0_0j9 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10113_0_0v (by simp) n10113_0_0t9
private theorem n10113_0_0j4 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10113_valid endpointValue10114_valid endpointPass10113_4
private theorem n10113_0_0j10 : SpanFeatureComponent (atomOwner ⟨10113,by decide⟩) 136 (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10113_valid endpointValue10114_valid endpointPass10113_10
theorem atomReplay10113 : Numerics.SpanFeatureBounds (atomOwner ⟨10113,by decide⟩) (atomSpan ⟨10113,by decide⟩) (atomLeft ⟨10113,by decide⟩) (atomRight ⟨10113,by decide⟩) := by
  have hs : atomSpan ⟨10113,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10113,by decide⟩ = (⟨1147251313,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10113,by decide⟩ = (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10113_0_0j0
  · exact n10113_0_0j1
  · exact n10113_0_0j2
  · exact n10113_0_0j3
  · exact n10113_0_0j4
  · exact n10113_0_0j5
  · exact n10113_0_0j6
  · exact n10113_0_0j7
  · exact n10113_0_0j8
  · exact n10113_0_0j9
  · exact n10113_0_0j10
private theorem n10114_0_0j0 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t0
private theorem n10114_0_0j1 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t1
private theorem n10114_0_0j2 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t2
private theorem n10114_0_0j3 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t3
private theorem n10114_0_0j5 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t5
private theorem n10114_0_0j6 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10114_0_0v (fun _ => activeSpan136) n10114_0_0t6
private theorem n10114_0_0j7 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t7
private theorem n10114_0_0j8 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t8
private theorem n10114_0_0j9 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10114_0_0v (by simp) n10114_0_0t9
private theorem n10114_0_0j4 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10114_valid endpointValue10115_valid endpointPass10114_4
private theorem n10114_0_0j10 : SpanFeatureComponent (atomOwner ⟨10114,by decide⟩) 136 (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10114_valid endpointValue10115_valid endpointPass10114_10
theorem atomReplay10114 : Numerics.SpanFeatureBounds (atomOwner ⟨10114,by decide⟩) (atomSpan ⟨10114,by decide⟩) (atomLeft ⟨10114,by decide⟩) (atomRight ⟨10114,by decide⟩) := by
  have hs : atomSpan ⟨10114,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10114,by decide⟩ = (⟨3872020969,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10114,by decide⟩ = (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10114_0_0j0
  · exact n10114_0_0j1
  · exact n10114_0_0j2
  · exact n10114_0_0j3
  · exact n10114_0_0j4
  · exact n10114_0_0j5
  · exact n10114_0_0j6
  · exact n10114_0_0j7
  · exact n10114_0_0j8
  · exact n10114_0_0j9
  · exact n10114_0_0j10
private theorem n10115_0_0j0 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t0
private theorem n10115_0_0j1 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t1
private theorem n10115_0_0j2 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t2
private theorem n10115_0_0j3 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t3
private theorem n10115_0_0j5 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t5
private theorem n10115_0_0j6 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10115_0_0v (fun _ => activeSpan136) n10115_0_0t6
private theorem n10115_0_0j7 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t7
private theorem n10115_0_0j8 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t8
private theorem n10115_0_0j9 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10115_0_0v (by simp) n10115_0_0t9
private theorem n10115_0_0j4 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10115_valid endpointValue10116_valid endpointPass10115_4
private theorem n10115_0_0j10 : SpanFeatureComponent (atomOwner ⟨10115,by decide⟩) 136 (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) (⟨280101,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10115_valid endpointValue10116_valid endpointPass10115_10
theorem atomReplay10115 : Numerics.SpanFeatureBounds (atomOwner ⟨10115,by decide⟩) (atomSpan ⟨10115,by decide⟩) (atomLeft ⟨10115,by decide⟩) (atomRight ⟨10115,by decide⟩) := by
  have hs : atomSpan ⟨10115,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10115,by decide⟩ = (⟨30976549201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10115,by decide⟩ = (⟨280101,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10115_0_0j0
  · exact n10115_0_0j1
  · exact n10115_0_0j2
  · exact n10115_0_0j3
  · exact n10115_0_0j4
  · exact n10115_0_0j5
  · exact n10115_0_0j6
  · exact n10115_0_0j7
  · exact n10115_0_0j8
  · exact n10115_0_0j9
  · exact n10115_0_0j10
private theorem n10116_0_0j0 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t0
private theorem n10116_0_0j1 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t1
private theorem n10116_0_0j2 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t2
private theorem n10116_0_0j3 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t3
private theorem n10116_0_0j5 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t5
private theorem n10116_0_0j6 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10116_0_0v (fun _ => activeSpan136) n10116_0_0t6
private theorem n10116_0_0j7 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t7
private theorem n10116_0_0j8 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t8
private theorem n10116_0_0j9 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10116_0_0v (by simp) n10116_0_0t9
private theorem n10116_0_0j4 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10116_valid endpointValue10117_valid endpointPass10116_4
private theorem n10116_0_0j10 : SpanFeatureComponent (atomOwner ⟨10116,by decide⟩) 136 (⟨280101,409600,by decide,by decide⟩ : ℚ) (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10116_valid endpointValue10117_valid endpointPass10116_10
theorem atomReplay10116 : Numerics.SpanFeatureBounds (atomOwner ⟨10116,by decide⟩) (atomSpan ⟨10116,by decide⟩) (atomLeft ⟨10116,by decide⟩) (atomRight ⟨10116,by decide⟩) := by
  have hs : atomSpan ⟨10116,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10116,by decide⟩ = (⟨280101,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10116,by decide⟩ = (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10116_0_0j0
  · exact n10116_0_0j1
  · exact n10116_0_0j2
  · exact n10116_0_0j3
  · exact n10116_0_0j4
  · exact n10116_0_0j5
  · exact n10116_0_0j6
  · exact n10116_0_0j7
  · exact n10116_0_0j8
  · exact n10116_0_0j9
  · exact n10116_0_0j10
private theorem n10117_0_0j0 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t0
private theorem n10117_0_0j1 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t1
private theorem n10117_0_0j2 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t2
private theorem n10117_0_0j3 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t3
private theorem n10117_0_0j5 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t5
private theorem n10117_0_0j6 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10117_0_0v (fun _ => activeSpan136) n10117_0_0t6
private theorem n10117_0_0j7 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t7
private theorem n10117_0_0j8 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t8
private theorem n10117_0_0j9 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10117_0_0v (by simp) n10117_0_0t9
private theorem n10117_0_0j4 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10117_valid endpointValue10118_valid endpointPass10117_4
private theorem n10117_0_0j10 : SpanFeatureComponent (atomOwner ⟨10117,by decide⟩) 136 (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10117_valid endpointValue10118_valid endpointPass10117_10
theorem atomReplay10117 : Numerics.SpanFeatureBounds (atomOwner ⟨10117,by decide⟩) (atomSpan ⟨10117,by decide⟩) (atomLeft ⟨10117,by decide⟩) (atomRight ⟨10117,by decide⟩) := by
  have hs : atomSpan ⟨10117,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10117,by decide⟩ = (⟨30977309519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10117,by decide⟩ = (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10117_0_0j0
  · exact n10117_0_0j1
  · exact n10117_0_0j2
  · exact n10117_0_0j3
  · exact n10117_0_0j4
  · exact n10117_0_0j5
  · exact n10117_0_0j6
  · exact n10117_0_0j7
  · exact n10117_0_0j8
  · exact n10117_0_0j9
  · exact n10117_0_0j10
private theorem n10118_0_0j0 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t0
private theorem n10118_0_0j1 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t1
private theorem n10118_0_0j2 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t2
private theorem n10118_0_0j3 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t3
private theorem n10118_0_0j5 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t5
private theorem n10118_0_0j6 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10118_0_0v (fun _ => activeSpan136) n10118_0_0t6
private theorem n10118_0_0j7 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t7
private theorem n10118_0_0j8 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t8
private theorem n10118_0_0j9 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10118_0_0v (by simp) n10118_0_0t9
private theorem n10118_0_0j4 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10118_valid endpointValue10119_valid endpointPass10118_4
private theorem n10118_0_0j10 : SpanFeatureComponent (atomOwner ⟨10118,by decide⟩) 136 (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10118_valid endpointValue10119_valid endpointPass10118_10
theorem atomReplay10118 : Numerics.SpanFeatureBounds (atomOwner ⟨10118,by decide⟩) (atomSpan ⟨10118,by decide⟩) (atomLeft ⟨10118,by decide⟩) (atomRight ⟨10118,by decide⟩) := by
  have hs : atomSpan ⟨10118,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10118,by decide⟩ = (⟨3872211047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10118,by decide⟩ = (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10118_0_0j0
  · exact n10118_0_0j1
  · exact n10118_0_0j2
  · exact n10118_0_0j3
  · exact n10118_0_0j4
  · exact n10118_0_0j5
  · exact n10118_0_0j6
  · exact n10118_0_0j7
  · exact n10118_0_0j8
  · exact n10118_0_0j9
  · exact n10118_0_0j10
private theorem n10119_0_0j0 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t0
private theorem n10119_0_0j1 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t1
private theorem n10119_0_0j2 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t2
private theorem n10119_0_0j3 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t3
private theorem n10119_0_0j5 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t5
private theorem n10119_0_0j6 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10119_0_0v (fun _ => activeSpan136) n10119_0_0t6
private theorem n10119_0_0j7 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t7
private theorem n10119_0_0j8 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t8
private theorem n10119_0_0j9 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10119_0_0v (by simp) n10119_0_0t9
private theorem n10119_0_0j4 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10119_valid endpointValue10120_valid endpointPass10119_4
private theorem n10119_0_0j10 : SpanFeatureComponent (atomOwner ⟨10119,by decide⟩) 136 (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) (⟨484038179,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10119_valid endpointValue10120_valid endpointPass10119_10
theorem atomReplay10119 : Numerics.SpanFeatureBounds (atomOwner ⟨10119,by decide⟩) (atomSpan ⟨10119,by decide⟩) (atomLeft ⟨10119,by decide⟩) (atomRight ⟨10119,by decide⟩) := by
  have hs : atomSpan ⟨10119,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10119,by decide⟩ = (⟨1147335791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10119,by decide⟩ = (⟨484038179,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10119_0_0j0
  · exact n10119_0_0j1
  · exact n10119_0_0j2
  · exact n10119_0_0j3
  · exact n10119_0_0j4
  · exact n10119_0_0j5
  · exact n10119_0_0j6
  · exact n10119_0_0j7
  · exact n10119_0_0j8
  · exact n10119_0_0j9
  · exact n10119_0_0j10
private theorem n10120_0_0j0 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t0
private theorem n10120_0_0j1 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t1
private theorem n10120_0_0j2 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t2
private theorem n10120_0_0j3 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t3
private theorem n10120_0_0j5 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t5
private theorem n10120_0_0j6 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10120_0_0v (fun _ => activeSpan136) n10120_0_0t6
private theorem n10120_0_0j7 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t7
private theorem n10120_0_0j8 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t8
private theorem n10120_0_0j9 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10120_0_0v (by simp) n10120_0_0t9
private theorem n10120_0_0j4 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10120_valid endpointValue10121_valid endpointPass10120_4
private theorem n10120_0_0j10 : SpanFeatureComponent (atomOwner ⟨10120,by decide⟩) 136 (⟨484038179,707788800,by decide,by decide⟩ : ℚ) (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10120_valid endpointValue10121_valid endpointPass10120_10
theorem atomReplay10120 : Numerics.SpanFeatureBounds (atomOwner ⟨10120,by decide⟩) (atomSpan ⟨10120,by decide⟩) (atomLeft ⟨10120,by decide⟩) (atomRight ⟨10120,by decide⟩) := by
  have hs : atomSpan ⟨10120,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10120,by decide⟩ = (⟨484038179,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10120,by decide⟩ = (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10120_0_0j0
  · exact n10120_0_0j1
  · exact n10120_0_0j2
  · exact n10120_0_0j3
  · exact n10120_0_0j4
  · exact n10120_0_0j5
  · exact n10120_0_0j6
  · exact n10120_0_0j7
  · exact n10120_0_0j8
  · exact n10120_0_0j9
  · exact n10120_0_0j10
private theorem n10121_0_0j0 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t0
private theorem n10121_0_0j1 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t1
private theorem n10121_0_0j2 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t2
private theorem n10121_0_0j3 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t3
private theorem n10121_0_0j5 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t5
private theorem n10121_0_0j6 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10121_0_0v (fun _ => activeSpan136) n10121_0_0t6
private theorem n10121_0_0j7 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t7
private theorem n10121_0_0j8 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t8
private theorem n10121_0_0j9 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10121_0_0v (by simp) n10121_0_0t9
private theorem n10121_0_0j4 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10121_valid endpointValue10122_valid endpointPass10121_4
private theorem n10121_0_0j10 : SpanFeatureComponent (atomOwner ⟨10121,by decide⟩) 136 (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) (⟨143422199,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10121_valid endpointValue10122_valid endpointPass10121_10
theorem atomReplay10121 : Numerics.SpanFeatureBounds (atomOwner ⟨10121,by decide⟩) (atomSpan ⟨10121,by decide⟩) (atomLeft ⟨10121,by decide⟩) (atomRight ⟨10121,by decide⟩) := by
  have hs : atomSpan ⟨10121,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10121,by decide⟩ = (⟨30978819667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10121,by decide⟩ = (⟨143422199,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10121_0_0j0
  · exact n10121_0_0j1
  · exact n10121_0_0j2
  · exact n10121_0_0j3
  · exact n10121_0_0j4
  · exact n10121_0_0j5
  · exact n10121_0_0j6
  · exact n10121_0_0j7
  · exact n10121_0_0j8
  · exact n10121_0_0j9
  · exact n10121_0_0j10
private theorem n10122_0_0j0 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t0
private theorem n10122_0_0j1 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t1
private theorem n10122_0_0j2 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t2
private theorem n10122_0_0j3 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t3
private theorem n10122_0_0j5 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t5
private theorem n10122_0_0j6 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10122_0_0v (fun _ => activeSpan136) n10122_0_0t6
private theorem n10122_0_0j7 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t7
private theorem n10122_0_0j8 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t8
private theorem n10122_0_0j9 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10122_0_0v (by simp) n10122_0_0t9
private theorem n10122_0_0j4 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10122_valid endpointValue10123_valid endpointPass10122_4
private theorem n10122_0_0j10 : SpanFeatureComponent (atomOwner ⟨10122,by decide⟩) 136 (⟨143422199,209715200,by decide,by decide⟩ : ℚ) (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10122_valid endpointValue10123_valid endpointPass10122_10
theorem atomReplay10122 : Numerics.SpanFeatureBounds (atomOwner ⟨10122,by decide⟩) (atomSpan ⟨10122,by decide⟩) (atomLeft ⟨10122,by decide⟩) (atomRight ⟨10122,by decide⟩) := by
  have hs : atomSpan ⟨10122,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10122,by decide⟩ = (⟨143422199,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10122,by decide⟩ = (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10122_0_0j0
  · exact n10122_0_0j1
  · exact n10122_0_0j2
  · exact n10122_0_0j3
  · exact n10122_0_0j4
  · exact n10122_0_0j5
  · exact n10122_0_0j6
  · exact n10122_0_0j7
  · exact n10122_0_0j8
  · exact n10122_0_0j9
  · exact n10122_0_0j10
private theorem n10123_0_0j0 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t0
private theorem n10123_0_0j1 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t1
private theorem n10123_0_0j2 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t2
private theorem n10123_0_0j3 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t3
private theorem n10123_0_0j5 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t5
private theorem n10123_0_0j6 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10123_0_0v (fun _ => activeSpan136) n10123_0_0t6
private theorem n10123_0_0j7 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t7
private theorem n10123_0_0j8 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t8
private theorem n10123_0_0j9 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10123_0_0v (by simp) n10123_0_0t9
private theorem n10123_0_0j4 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10123_valid endpointValue10124_valid endpointPass10123_4
private theorem n10123_0_0j10 : SpanFeatureComponent (atomOwner ⟨10123,by decide⟩) 136 (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) (⟨60507701,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10123_valid endpointValue10124_valid endpointPass10123_10
theorem atomReplay10123 : Numerics.SpanFeatureBounds (atomOwner ⟨10123,by decide⟩) (atomSpan ⟨10123,by decide⟩) (atomLeft ⟨10123,by decide⟩) (atomRight ⟨10123,by decide⟩) := by
  have hs : atomSpan ⟨10123,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10123,by decide⟩ = (⟨30979569401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10123,by decide⟩ = (⟨60507701,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10123_0_0j0
  · exact n10123_0_0j1
  · exact n10123_0_0j2
  · exact n10123_0_0j3
  · exact n10123_0_0j4
  · exact n10123_0_0j5
  · exact n10123_0_0j6
  · exact n10123_0_0j7
  · exact n10123_0_0j8
  · exact n10123_0_0j9
  · exact n10123_0_0j10
private theorem n10124_0_0j0 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t0
private theorem n10124_0_0j1 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t1
private theorem n10124_0_0j2 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t2
private theorem n10124_0_0j3 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t3
private theorem n10124_0_0j5 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t5
private theorem n10124_0_0j6 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10124_0_0v (fun _ => activeSpan136) n10124_0_0t6
private theorem n10124_0_0j7 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t7
private theorem n10124_0_0j8 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t8
private theorem n10124_0_0j9 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10124_0_0v (by simp) n10124_0_0t9
private theorem n10124_0_0j4 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10124_valid endpointValue10125_valid endpointPass10124_4
private theorem n10124_0_0j10 : SpanFeatureComponent (atomOwner ⟨10124,by decide⟩) 136 (⟨60507701,88473600,by decide,by decide⟩ : ℚ) (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10124_valid endpointValue10125_valid endpointPass10124_10
theorem atomReplay10124 : Numerics.SpanFeatureBounds (atomOwner ⟨10124,by decide⟩) (atomSpan ⟨10124,by decide⟩) (atomLeft ⟨10124,by decide⟩) (atomRight ⟨10124,by decide⟩) := by
  have hs : atomSpan ⟨10124,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10124,by decide⟩ = (⟨60507701,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10124,by decide⟩ = (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10124_0_0j0
  · exact n10124_0_0j1
  · exact n10124_0_0j2
  · exact n10124_0_0j3
  · exact n10124_0_0j4
  · exact n10124_0_0j5
  · exact n10124_0_0j6
  · exact n10124_0_0j7
  · exact n10124_0_0j8
  · exact n10124_0_0j9
  · exact n10124_0_0j10
private theorem n10125_0_0j0 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t0
private theorem n10125_0_0j1 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t1
private theorem n10125_0_0j2 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t2
private theorem n10125_0_0j3 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t3
private theorem n10125_0_0j5 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t5
private theorem n10125_0_0j6 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10125_0_0v (fun _ => activeSpan136) n10125_0_0t6
private theorem n10125_0_0j7 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t7
private theorem n10125_0_0j8 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t8
private theorem n10125_0_0j9 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10125_0_0v (by simp) n10125_0_0t9
private theorem n10125_0_0j4 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10125_valid endpointValue10126_valid endpointPass10125_4
private theorem n10125_0_0j10 : SpanFeatureComponent (atomOwner ⟨10125,by decide⟩) 136 (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10125_valid endpointValue10126_valid endpointPass10125_10
theorem atomReplay10125 : Numerics.SpanFeatureBounds (atomOwner ⟨10125,by decide⟩) (atomSpan ⟨10125,by decide⟩) (atomLeft ⟨10125,by decide⟩) (atomRight ⟨10125,by decide⟩) := by
  have hs : atomSpan ⟨10125,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10125,by decide⟩ = (⟨1147419093,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10125,by decide⟩ = (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10125_0_0j0
  · exact n10125_0_0j1
  · exact n10125_0_0j2
  · exact n10125_0_0j3
  · exact n10125_0_0j4
  · exact n10125_0_0j5
  · exact n10125_0_0j6
  · exact n10125_0_0j7
  · exact n10125_0_0j8
  · exact n10125_0_0j9
  · exact n10125_0_0j10
private theorem n10126_0_0j0 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t0
private theorem n10126_0_0j1 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t1
private theorem n10126_0_0j2 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t2
private theorem n10126_0_0j3 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t3
private theorem n10126_0_0j5 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t5
private theorem n10126_0_0j6 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10126_0_0v (fun _ => activeSpan136) n10126_0_0t6
private theorem n10126_0_0j7 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t7
private theorem n10126_0_0j8 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t8
private theorem n10126_0_0j9 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10126_0_0v (by simp) n10126_0_0t9
private theorem n10126_0_0j4 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10126_valid endpointValue10127_valid endpointPass10126_4
private theorem n10126_0_0j10 : SpanFeatureComponent (atomOwner ⟨10126,by decide⟩) 136 (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10126_valid endpointValue10127_valid endpointPass10126_10
theorem atomReplay10126 : Numerics.SpanFeatureBounds (atomOwner ⟨10126,by decide⟩) (atomSpan ⟨10126,by decide⟩) (atomLeft ⟨10126,by decide⟩) (atomRight ⟨10126,by decide⟩) := by
  have hs : atomSpan ⟨10126,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10126,by decide⟩ = (⟨3872585899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10126,by decide⟩ = (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10126_0_0j0
  · exact n10126_0_0j1
  · exact n10126_0_0j2
  · exact n10126_0_0j3
  · exact n10126_0_0j4
  · exact n10126_0_0j5
  · exact n10126_0_0j6
  · exact n10126_0_0j7
  · exact n10126_0_0j8
  · exact n10126_0_0j9
  · exact n10126_0_0j10
private theorem n10127_0_0j0 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t0
private theorem n10127_0_0j1 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t1
private theorem n10127_0_0j2 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t2
private theorem n10127_0_0j3 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t3
private theorem n10127_0_0j5 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t5
private theorem n10127_0_0j6 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10127_0_0v (fun _ => activeSpan136) n10127_0_0t6
private theorem n10127_0_0j7 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t7
private theorem n10127_0_0j8 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t8
private theorem n10127_0_0j9 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10127_0_0v (by simp) n10127_0_0t9
private theorem n10127_0_0j4 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10127_valid endpointValue10128_valid endpointPass10127_4
private theorem n10127_0_0j10 : SpanFeatureComponent (atomOwner ⟨10127,by decide⟩) 136 (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) (⟨17929067,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10127_valid endpointValue10128_valid endpointPass10127_10
theorem atomReplay10127 : Numerics.SpanFeatureBounds (atomOwner ⟨10127,by decide⟩) (atomSpan ⟨10127,by decide⟩) (atomLeft ⟨10127,by decide⟩) (atomRight ⟨10127,by decide⟩) := by
  have hs : atomSpan ⟨10127,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10127,by decide⟩ = (⟨30981057949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10127,by decide⟩ = (⟨17929067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10127_0_0j0
  · exact n10127_0_0j1
  · exact n10127_0_0j2
  · exact n10127_0_0j3
  · exact n10127_0_0j4
  · exact n10127_0_0j5
  · exact n10127_0_0j6
  · exact n10127_0_0j7
  · exact n10127_0_0j8
  · exact n10127_0_0j9
  · exact n10127_0_0j10
private theorem n10128_0_0j0 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t0
private theorem n10128_0_0j1 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t1
private theorem n10128_0_0j2 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t2
private theorem n10128_0_0j3 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t3
private theorem n10128_0_0j5 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t5
private theorem n10128_0_0j6 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10128_0_0v (fun _ => activeSpan136) n10128_0_0t6
private theorem n10128_0_0j7 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t7
private theorem n10128_0_0j8 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t8
private theorem n10128_0_0j9 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10128_0_0v (by simp) n10128_0_0t9
private theorem n10128_0_0j4 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10128_valid endpointValue10129_valid endpointPass10128_4
private theorem n10128_0_0j10 : SpanFeatureComponent (atomOwner ⟨10128,by decide⟩) 136 (⟨17929067,26214400,by decide,by decide⟩ : ℚ) (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10128_valid endpointValue10129_valid endpointPass10128_10
theorem atomReplay10128 : Numerics.SpanFeatureBounds (atomOwner ⟨10128,by decide⟩) (atomSpan ⟨10128,by decide⟩) (atomLeft ⟨10128,by decide⟩) (atomRight ⟨10128,by decide⟩) := by
  have hs : atomSpan ⟨10128,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10128,by decide⟩ = (⟨17929067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10128,by decide⟩ = (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10128_0_0j0
  · exact n10128_0_0j1
  · exact n10128_0_0j2
  · exact n10128_0_0j3
  · exact n10128_0_0j4
  · exact n10128_0_0j5
  · exact n10128_0_0j6
  · exact n10128_0_0j7
  · exact n10128_0_0j8
  · exact n10128_0_0j9
  · exact n10128_0_0j10
private theorem n10129_0_0j0 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t0
private theorem n10129_0_0j1 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t1
private theorem n10129_0_0j2 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t2
private theorem n10129_0_0j3 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t3
private theorem n10129_0_0j5 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t5
private theorem n10129_0_0j6 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10129_0_0v (fun _ => activeSpan136) n10129_0_0t6
private theorem n10129_0_0j7 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t7
private theorem n10129_0_0j8 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t8
private theorem n10129_0_0j9 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10129_0_0v (by simp) n10129_0_0t9
private theorem n10129_0_0j4 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10129_valid endpointValue10130_valid endpointPass10129_4
private theorem n10129_0_0j10 : SpanFeatureComponent (atomOwner ⟨10129,by decide⟩) 136 (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10129_valid endpointValue10130_valid endpointPass10129_10
theorem atomReplay10129 : Numerics.SpanFeatureBounds (atomOwner ⟨10129,by decide⟩) (atomSpan ⟨10129,by decide⟩) (atomLeft ⟨10129,by decide⟩) (atomRight ⟨10129,by decide⟩) := by
  have hs : atomSpan ⟨10129,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10129,by decide⟩ = (⟨30981796667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10129,by decide⟩ = (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10129_0_0j0
  · exact n10129_0_0j1
  · exact n10129_0_0j2
  · exact n10129_0_0j3
  · exact n10129_0_0j4
  · exact n10129_0_0j5
  · exact n10129_0_0j6
  · exact n10129_0_0j7
  · exact n10129_0_0j8
  · exact n10129_0_0j9
  · exact n10129_0_0j10
private theorem n10130_0_0j0 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t0
private theorem n10130_0_0j1 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t1
private theorem n10130_0_0j2 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t2
private theorem n10130_0_0j3 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t3
private theorem n10130_0_0j5 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t5
private theorem n10130_0_0j6 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10130_0_0v (fun _ => activeSpan136) n10130_0_0t6
private theorem n10130_0_0j7 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t7
private theorem n10130_0_0j8 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t8
private theorem n10130_0_0j9 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10130_0_0v (by simp) n10130_0_0t9
private theorem n10130_0_0j4 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10130_valid endpointValue10131_valid endpointPass10130_4
private theorem n10130_0_0j10 : SpanFeatureComponent (atomOwner ⟨10130,by decide⟩) 136 (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10130_valid endpointValue10131_valid endpointPass10130_10
theorem atomReplay10130 : Numerics.SpanFeatureBounds (atomOwner ⟨10130,by decide⟩) (atomSpan ⟨10130,by decide⟩) (atomLeft ⟨10130,by decide⟩) (atomRight ⟨10130,by decide⟩) := by
  have hs : atomSpan ⟨10130,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10130,by decide⟩ = (⟨3872770577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10130,by decide⟩ = (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10130_0_0j0
  · exact n10130_0_0j1
  · exact n10130_0_0j2
  · exact n10130_0_0j3
  · exact n10130_0_0j4
  · exact n10130_0_0j5
  · exact n10130_0_0j6
  · exact n10130_0_0j7
  · exact n10130_0_0j8
  · exact n10130_0_0j9
  · exact n10130_0_0j10
private theorem n10131_0_0j0 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t0
private theorem n10131_0_0j1 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t1
private theorem n10131_0_0j2 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t2
private theorem n10131_0_0j3 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t3
private theorem n10131_0_0j5 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t5
private theorem n10131_0_0j6 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10131_0_0v (fun _ => activeSpan136) n10131_0_0t6
private theorem n10131_0_0j7 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t7
private theorem n10131_0_0j8 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t8
private theorem n10131_0_0j9 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10131_0_0v (by simp) n10131_0_0t9
private theorem n10131_0_0j4 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10131_valid endpointValue10132_valid endpointPass10131_4
private theorem n10131_0_0j10 : SpanFeatureComponent (atomOwner ⟨10131,by decide⟩) 136 (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) (⟨945523,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10131_valid endpointValue10132_valid endpointPass10131_10
theorem atomReplay10131 : Numerics.SpanFeatureBounds (atomOwner ⟨10131,by decide⟩) (atomSpan ⟨10131,by decide⟩) (atomLeft ⟨10131,by decide⟩) (atomRight ⟨10131,by decide⟩) := by
  have hs : atomSpan ⟨10131,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10131,by decide⟩ = (⟨1147501171,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10131,by decide⟩ = (⟨945523,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10131_0_0j0
  · exact n10131_0_0j1
  · exact n10131_0_0j2
  · exact n10131_0_0j3
  · exact n10131_0_0j4
  · exact n10131_0_0j5
  · exact n10131_0_0j6
  · exact n10131_0_0j7
  · exact n10131_0_0j8
  · exact n10131_0_0j9
  · exact n10131_0_0j10
private theorem n10132_0_0j0 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t0
private theorem n10132_0_0j1 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t1
private theorem n10132_0_0j2 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t2
private theorem n10132_0_0j3 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t3
private theorem n10132_0_0j5 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t5
private theorem n10132_0_0j6 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10132_0_0v (fun _ => activeSpan136) n10132_0_0t6
private theorem n10132_0_0j7 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t7
private theorem n10132_0_0j8 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t8
private theorem n10132_0_0j9 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10132_0_0v (by simp) n10132_0_0t9
private theorem n10132_0_0j4 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10132_valid endpointValue10133_valid endpointPass10132_4
private theorem n10132_0_0j10 : SpanFeatureComponent (atomOwner ⟨10132,by decide⟩) 136 (⟨945523,1382400,by decide,by decide⟩ : ℚ) (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10132_valid endpointValue10133_valid endpointPass10132_10
theorem atomReplay10132 : Numerics.SpanFeatureBounds (atomOwner ⟨10132,by decide⟩) (atomSpan ⟨10132,by decide⟩) (atomLeft ⟨10132,by decide⟩) (atomRight ⟨10132,by decide⟩) := by
  have hs : atomSpan ⟨10132,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10132,by decide⟩ = (⟨945523,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10132,by decide⟩ = (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10132_0_0j0
  · exact n10132_0_0j1
  · exact n10132_0_0j2
  · exact n10132_0_0j3
  · exact n10132_0_0j4
  · exact n10132_0_0j5
  · exact n10132_0_0j6
  · exact n10132_0_0j7
  · exact n10132_0_0j8
  · exact n10132_0_0j9
  · exact n10132_0_0j10
private theorem n10133_0_0j0 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t0
private theorem n10133_0_0j1 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t1
private theorem n10133_0_0j2 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t2
private theorem n10133_0_0j3 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t3
private theorem n10133_0_0j5 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t5
private theorem n10133_0_0j6 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10133_0_0v (fun _ => activeSpan136) n10133_0_0t6
private theorem n10133_0_0j7 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t7
private theorem n10133_0_0j8 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t8
private theorem n10133_0_0j9 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10133_0_0v (by simp) n10133_0_0t9
private theorem n10133_0_0j4 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10133_valid endpointValue10134_valid endpointPass10133_4
private theorem n10133_0_0j10 : SpanFeatureComponent (atomOwner ⟨10133,by decide⟩) 136 (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) (⟨143442717,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10133_valid endpointValue10134_valid endpointPass10133_10
theorem atomReplay10133 : Numerics.SpanFeatureBounds (atomOwner ⟨10133,by decide⟩) (atomSpan ⟨10133,by decide⟩) (atomLeft ⟨10133,by decide⟩) (atomRight ⟨10133,by decide⟩) := by
  have hs : atomSpan ⟨10133,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10133,by decide⟩ = (⟨30983262751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10133,by decide⟩ = (⟨143442717,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10133_0_0j0
  · exact n10133_0_0j1
  · exact n10133_0_0j2
  · exact n10133_0_0j3
  · exact n10133_0_0j4
  · exact n10133_0_0j5
  · exact n10133_0_0j6
  · exact n10133_0_0j7
  · exact n10133_0_0j8
  · exact n10133_0_0j9
  · exact n10133_0_0j10
private theorem n10134_0_0j0 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t0
private theorem n10134_0_0j1 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t1
private theorem n10134_0_0j2 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t2
private theorem n10134_0_0j3 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t3
private theorem n10134_0_0j5 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t5
private theorem n10134_0_0j6 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10134_0_0v (fun _ => activeSpan136) n10134_0_0t6
private theorem n10134_0_0j7 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t7
private theorem n10134_0_0j8 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t8
private theorem n10134_0_0j9 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10134_0_0v (by simp) n10134_0_0t9
private theorem n10134_0_0j4 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10134_valid endpointValue10135_valid endpointPass10134_4
private theorem n10134_0_0j10 : SpanFeatureComponent (atomOwner ⟨10134,by decide⟩) 136 (⟨143442717,209715200,by decide,by decide⟩ : ℚ) (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10134_valid endpointValue10135_valid endpointPass10134_10
theorem atomReplay10134 : Numerics.SpanFeatureBounds (atomOwner ⟨10134,by decide⟩) (atomSpan ⟨10134,by decide⟩) (atomLeft ⟨10134,by decide⟩) (atomRight ⟨10134,by decide⟩) := by
  have hs : atomSpan ⟨10134,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10134,by decide⟩ = (⟨143442717,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10134,by decide⟩ = (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10134_0_0j0
  · exact n10134_0_0j1
  · exact n10134_0_0j2
  · exact n10134_0_0j3
  · exact n10134_0_0j4
  · exact n10134_0_0j5
  · exact n10134_0_0j6
  · exact n10134_0_0j7
  · exact n10134_0_0j8
  · exact n10134_0_0j9
  · exact n10134_0_0j10
private theorem n10135_0_0j0 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t0
private theorem n10135_0_0j1 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t1
private theorem n10135_0_0j2 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t2
private theorem n10135_0_0j3 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t3
private theorem n10135_0_0j5 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t5
private theorem n10135_0_0j6 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10135_0_0v (fun _ => activeSpan136) n10135_0_0t6
private theorem n10135_0_0j7 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t7
private theorem n10135_0_0j8 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t8
private theorem n10135_0_0j9 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10135_0_0v (by simp) n10135_0_0t9
private theorem n10135_0_0j4 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10135_valid endpointValue10136_valid endpointPass10135_4
private theorem n10135_0_0j10 : SpanFeatureComponent (atomOwner ⟨10135,by decide⟩) 136 (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) (⟨484130503,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10135_valid endpointValue10136_valid endpointPass10135_10
theorem atomReplay10135 : Numerics.SpanFeatureBounds (atomOwner ⟨10135,by decide⟩) (atomSpan ⟨10135,by decide⟩) (atomLeft ⟨10135,by decide⟩) (atomRight ⟨10135,by decide⟩) := by
  have hs : atomSpan ⟨10135,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10135,by decide⟩ = (⟨30983990021,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10135,by decide⟩ = (⟨484130503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10135_0_0j0
  · exact n10135_0_0j1
  · exact n10135_0_0j2
  · exact n10135_0_0j3
  · exact n10135_0_0j4
  · exact n10135_0_0j5
  · exact n10135_0_0j6
  · exact n10135_0_0j7
  · exact n10135_0_0j8
  · exact n10135_0_0j9
  · exact n10135_0_0j10
private theorem n10136_0_0j0 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t0
private theorem n10136_0_0j1 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t1
private theorem n10136_0_0j2 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t2
private theorem n10136_0_0j3 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t3
private theorem n10136_0_0j5 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t5
private theorem n10136_0_0j6 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10136_0_0v (fun _ => activeSpan136) n10136_0_0t6
private theorem n10136_0_0j7 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t7
private theorem n10136_0_0j8 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t8
private theorem n10136_0_0j9 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10136_0_0v (by simp) n10136_0_0t9
private theorem n10136_0_0j4 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10136_valid endpointValue10137_valid endpointPass10136_4
private theorem n10136_0_0j10 : SpanFeatureComponent (atomOwner ⟨10136,by decide⟩) 136 (⟨484130503,707788800,by decide,by decide⟩ : ℚ) (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10136_valid endpointValue10137_valid endpointPass10136_10
theorem atomReplay10136 : Numerics.SpanFeatureBounds (atomOwner ⟨10136,by decide⟩) (atomSpan ⟨10136,by decide⟩) (atomLeft ⟨10136,by decide⟩) (atomRight ⟨10136,by decide⟩) := by
  have hs : atomSpan ⟨10136,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10136,by decide⟩ = (⟨484130503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10136,by decide⟩ = (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10136_0_0j0
  · exact n10136_0_0j1
  · exact n10136_0_0j2
  · exact n10136_0_0j3
  · exact n10136_0_0j4
  · exact n10136_0_0j5
  · exact n10136_0_0j6
  · exact n10136_0_0j7
  · exact n10136_0_0j8
  · exact n10136_0_0j9
  · exact n10136_0_0j10
private theorem n10137_0_0j0 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t0
private theorem n10137_0_0j1 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t1
private theorem n10137_0_0j2 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t2
private theorem n10137_0_0j3 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t3
private theorem n10137_0_0j5 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t5
private theorem n10137_0_0j6 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10137_0_0v (fun _ => activeSpan136) n10137_0_0t6
private theorem n10137_0_0j7 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t7
private theorem n10137_0_0j8 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t8
private theorem n10137_0_0j9 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10137_0_0v (by simp) n10137_0_0t9
private theorem n10137_0_0j4 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10137_valid endpointValue10138_valid endpointPass10137_4
private theorem n10137_0_0j10 : SpanFeatureComponent (atomOwner ⟨10137,by decide⟩) 136 (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10137_valid endpointValue10138_valid endpointPass10137_10
theorem atomReplay10137 : Numerics.SpanFeatureBounds (atomOwner ⟨10137,by decide⟩) (atomSpan ⟨10137,by decide⟩) (atomLeft ⟨10137,by decide⟩) (atomRight ⟨10137,by decide⟩) := by
  have hs : atomSpan ⟨10137,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10137,by decide⟩ = (⟨1147581977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10137,by decide⟩ = (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10137_0_0j0
  · exact n10137_0_0j1
  · exact n10137_0_0j2
  · exact n10137_0_0j3
  · exact n10137_0_0j4
  · exact n10137_0_0j5
  · exact n10137_0_0j6
  · exact n10137_0_0j7
  · exact n10137_0_0j8
  · exact n10137_0_0j9
  · exact n10137_0_0j10
private theorem n10138_0_0j0 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t0
private theorem n10138_0_0j1 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t1
private theorem n10138_0_0j2 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t2
private theorem n10138_0_0j3 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t3
private theorem n10138_0_0j5 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t5
private theorem n10138_0_0j6 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10138_0_0v (fun _ => activeSpan136) n10138_0_0t6
private theorem n10138_0_0j7 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t7
private theorem n10138_0_0j8 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t8
private theorem n10138_0_0j9 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10138_0_0v (by simp) n10138_0_0t9
private theorem n10138_0_0j4 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10138_valid endpointValue10139_valid endpointPass10138_4
private theorem n10138_0_0j10 : SpanFeatureComponent (atomOwner ⟨10138,by decide⟩) 136 (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10138_valid endpointValue10139_valid endpointPass10138_10
theorem atomReplay10138 : Numerics.SpanFeatureBounds (atomOwner ⟨10138,by decide⟩) (atomSpan ⟨10138,by decide⟩) (atomLeft ⟨10138,by decide⟩) (atomRight ⟨10138,by decide⟩) := by
  have hs : atomSpan ⟨10138,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10138,by decide⟩ = (⟨3873134197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10138,by decide⟩ = (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10138_0_0j0
  · exact n10138_0_0j1
  · exact n10138_0_0j2
  · exact n10138_0_0j3
  · exact n10138_0_0j4
  · exact n10138_0_0j5
  · exact n10138_0_0j6
  · exact n10138_0_0j7
  · exact n10138_0_0j8
  · exact n10138_0_0j9
  · exact n10138_0_0j10
private theorem n10139_0_0j0 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t0
private theorem n10139_0_0j1 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t1
private theorem n10139_0_0j2 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t2
private theorem n10139_0_0j3 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t3
private theorem n10139_0_0j5 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t5
private theorem n10139_0_0j6 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10139_0_0v (fun _ => activeSpan136) n10139_0_0t6
private theorem n10139_0_0j7 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t7
private theorem n10139_0_0j8 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t8
private theorem n10139_0_0j9 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10139_0_0v (by simp) n10139_0_0t9
private theorem n10139_0_0j4 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10139_valid endpointValue10140_valid endpointPass10139_4
private theorem n10139_0_0j10 : SpanFeatureComponent (atomOwner ⟨10139,by decide⟩) 136 (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) (⟨2241449,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10139_valid endpointValue10140_valid endpointPass10139_10
theorem atomReplay10139 : Numerics.SpanFeatureBounds (atomOwner ⟨10139,by decide⟩) (atomSpan ⟨10139,by decide⟩) (atomLeft ⟨10139,by decide⟩) (atomRight ⟨10139,by decide⟩) := by
  have hs : atomSpan ⟨10139,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10139,by decide⟩ = (⟨30985432777,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10139,by decide⟩ = (⟨2241449,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10139_0_0j0
  · exact n10139_0_0j1
  · exact n10139_0_0j2
  · exact n10139_0_0j3
  · exact n10139_0_0j4
  · exact n10139_0_0j5
  · exact n10139_0_0j6
  · exact n10139_0_0j7
  · exact n10139_0_0j8
  · exact n10139_0_0j9
  · exact n10139_0_0j10
private theorem n10140_0_0j0 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t0
private theorem n10140_0_0j1 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t1
private theorem n10140_0_0j2 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t2
private theorem n10140_0_0j3 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t3
private theorem n10140_0_0j5 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t5
private theorem n10140_0_0j6 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10140_0_0v (fun _ => activeSpan136) n10140_0_0t6
private theorem n10140_0_0j7 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t7
private theorem n10140_0_0j8 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t8
private theorem n10140_0_0j9 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10140_0_0v (by simp) n10140_0_0t9
private theorem n10140_0_0j4 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10140_valid endpointValue10141_valid endpointPass10140_4
private theorem n10140_0_0j10 : SpanFeatureComponent (atomOwner ⟨10140,by decide⟩) 136 (⟨2241449,3276800,by decide,by decide⟩ : ℚ) (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10140_valid endpointValue10141_valid endpointPass10140_10
theorem atomReplay10140 : Numerics.SpanFeatureBounds (atomOwner ⟨10140,by decide⟩) (atomSpan ⟨10140,by decide⟩) (atomLeft ⟨10140,by decide⟩) (atomRight ⟨10140,by decide⟩) := by
  have hs : atomSpan ⟨10140,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10140,by decide⟩ = (⟨2241449,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10140,by decide⟩ = (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10140_0_0j0
  · exact n10140_0_0j1
  · exact n10140_0_0j2
  · exact n10140_0_0j3
  · exact n10140_0_0j4
  · exact n10140_0_0j5
  · exact n10140_0_0j6
  · exact n10140_0_0j7
  · exact n10140_0_0j8
  · exact n10140_0_0j9
  · exact n10140_0_0j10
private theorem n10141_0_0j0 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t0
private theorem n10141_0_0j1 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t1
private theorem n10141_0_0j2 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t2
private theorem n10141_0_0j3 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t3
private theorem n10141_0_0j5 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t5
private theorem n10141_0_0j6 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10141_0_0v (fun _ => activeSpan136) n10141_0_0t6
private theorem n10141_0_0j7 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t7
private theorem n10141_0_0j8 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t8
private theorem n10141_0_0j9 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10141_0_0v (by simp) n10141_0_0t9
private theorem n10141_0_0j4 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10141_valid endpointValue10142_valid endpointPass10141_4
private theorem n10141_0_0j10 : SpanFeatureComponent (atomOwner ⟨10141,by decide⟩) 136 (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10141_valid endpointValue10142_valid endpointPass10141_10
theorem atomReplay10141 : Numerics.SpanFeatureBounds (atomOwner ⟨10141,by decide⟩) (atomSpan ⟨10141,by decide⟩) (atomLeft ⟨10141,by decide⟩) (atomRight ⟨10141,by decide⟩) := by
  have hs : atomSpan ⟨10141,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10141,by decide⟩ = (⟨30986148167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10141,by decide⟩ = (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10141_0_0j0
  · exact n10141_0_0j1
  · exact n10141_0_0j2
  · exact n10141_0_0j3
  · exact n10141_0_0j4
  · exact n10141_0_0j5
  · exact n10141_0_0j6
  · exact n10141_0_0j7
  · exact n10141_0_0j8
  · exact n10141_0_0j9
  · exact n10141_0_0j10
private theorem n10142_0_0j0 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t0
private theorem n10142_0_0j1 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t1
private theorem n10142_0_0j2 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t2
private theorem n10142_0_0j3 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t3
private theorem n10142_0_0j5 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t5
private theorem n10142_0_0j6 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10142_0_0v (fun _ => activeSpan136) n10142_0_0t6
private theorem n10142_0_0j7 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t7
private theorem n10142_0_0j8 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t8
private theorem n10142_0_0j9 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10142_0_0v (by simp) n10142_0_0t9
private theorem n10142_0_0j4 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10142_valid endpointValue10143_valid endpointPass10142_4
private theorem n10142_0_0j10 : SpanFeatureComponent (atomOwner ⟨10142,by decide⟩) 136 (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10142_valid endpointValue10143_valid endpointPass10142_10
theorem atomReplay10142 : Numerics.SpanFeatureBounds (atomOwner ⟨10142,by decide⟩) (atomSpan ⟨10142,by decide⟩) (atomLeft ⟨10142,by decide⟩) (atomRight ⟨10142,by decide⟩) := by
  have hs : atomSpan ⟨10142,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10142,by decide⟩ = (⟨3873313043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10142,by decide⟩ = (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10142_0_0j0
  · exact n10142_0_0j1
  · exact n10142_0_0j2
  · exact n10142_0_0j3
  · exact n10142_0_0j4
  · exact n10142_0_0j5
  · exact n10142_0_0j6
  · exact n10142_0_0j7
  · exact n10142_0_0j8
  · exact n10142_0_0j9
  · exact n10142_0_0j10
private theorem n10143_0_0j0 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t0
private theorem n10143_0_0j1 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t1
private theorem n10143_0_0j2 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t2
private theorem n10143_0_0j3 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t3
private theorem n10143_0_0j5 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t5
private theorem n10143_0_0j6 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10143_0_0v (fun _ => activeSpan136) n10143_0_0t6
private theorem n10143_0_0j7 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t7
private theorem n10143_0_0j8 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t8
private theorem n10143_0_0j9 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10143_0_0v (by simp) n10143_0_0t9
private theorem n10143_0_0j4 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10143_valid endpointValue10144_valid endpointPass10143_4
private theorem n10143_0_0j10 : SpanFeatureComponent (atomOwner ⟨10143,by decide⟩) 136 (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) (⟨484175213,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10143_valid endpointValue10144_valid endpointPass10143_10
theorem atomReplay10143 : Numerics.SpanFeatureBounds (atomOwner ⟨10143,by decide⟩) (atomSpan ⟨10143,by decide⟩) (atomLeft ⟨10143,by decide⟩) (atomRight ⟨10143,by decide⟩) := by
  have hs : atomSpan ⟨10143,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10143,by decide⟩ = (⟨1147661463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10143,by decide⟩ = (⟨484175213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10143_0_0j0
  · exact n10143_0_0j1
  · exact n10143_0_0j2
  · exact n10143_0_0j3
  · exact n10143_0_0j4
  · exact n10143_0_0j5
  · exact n10143_0_0j6
  · exact n10143_0_0j7
  · exact n10143_0_0j8
  · exact n10143_0_0j9
  · exact n10143_0_0j10

theorem replayPart316 : CoversIndices AtomReplayed 10112 10144 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10112 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10112
  · intro h
    exact atomReplay10113
  · intro h
    exact atomReplay10114
  · intro h
    exact atomReplay10115
  · intro h
    exact atomReplay10116
  · intro h
    exact atomReplay10117
  · intro h
    exact atomReplay10118
  · intro h
    exact atomReplay10119
  · intro h
    exact atomReplay10120
  · intro h
    exact atomReplay10121
  · intro h
    exact atomReplay10122
  · intro h
    exact atomReplay10123
  · intro h
    exact atomReplay10124
  · intro h
    exact atomReplay10125
  · intro h
    exact atomReplay10126
  · intro h
    exact atomReplay10127
  · intro h
    exact atomReplay10128
  · intro h
    exact atomReplay10129
  · intro h
    exact atomReplay10130
  · intro h
    exact atomReplay10131
  · intro h
    exact atomReplay10132
  · intro h
    exact atomReplay10133
  · intro h
    exact atomReplay10134
  · intro h
    exact atomReplay10135
  · intro h
    exact atomReplay10136
  · intro h
    exact atomReplay10137
  · intro h
    exact atomReplay10138
  · intro h
    exact atomReplay10139
  · intro h
    exact atomReplay10140
  · intro h
    exact atomReplay10141
  · intro h
    exact atomReplay10142
  · intro h
    exact atomReplay10143
end Frankl.CertificateFeature
