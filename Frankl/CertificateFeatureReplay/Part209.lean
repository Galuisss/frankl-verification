import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part209
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6688_0_0j0 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t0
private theorem n6688_0_0j1 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t1
private theorem n6688_0_0j2 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t2
private theorem n6688_0_0j3 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t3
private theorem n6688_0_0j5 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t5
private theorem n6688_0_0j6 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6688_0_0v (fun _ => activeSpan130) n6688_0_0t6
private theorem n6688_0_0j7 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t7
private theorem n6688_0_0j8 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t8
private theorem n6688_0_0j9 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6688_0_0v (by simp) n6688_0_0t9
private theorem n6688_0_0j4 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6688_valid endpointValue6689_valid endpointPass6688_4
private theorem n6688_0_0j10 : SpanFeatureComponent (atomOwner ⟨6688,by decide⟩) 130 (⟨92651609,141557760,by decide,by decide⟩ : ℚ) (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6688_valid endpointValue6689_valid endpointPass6688_10
theorem atomReplay6688 : Numerics.SpanFeatureBounds (atomOwner ⟨6688,by decide⟩) (atomSpan ⟨6688,by decide⟩) (atomLeft ⟨6688,by decide⟩) (atomRight ⟨6688,by decide⟩) := by
  have hs : atomSpan ⟨6688,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6688,by decide⟩ = (⟨92651609,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6688,by decide⟩ = (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6688_0_0j0
  · exact n6688_0_0j1
  · exact n6688_0_0j2
  · exact n6688_0_0j3
  · exact n6688_0_0j4
  · exact n6688_0_0j5
  · exact n6688_0_0j6
  · exact n6688_0_0j7
  · exact n6688_0_0j8
  · exact n6688_0_0j9
  · exact n6688_0_0j10
private theorem n6689_0_0j0 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t0
private theorem n6689_0_0j1 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t1
private theorem n6689_0_0j2 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t2
private theorem n6689_0_0j3 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t3
private theorem n6689_0_0j5 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t5
private theorem n6689_0_0j6 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6689_0_0v (fun _ => activeSpan130) n6689_0_0t6
private theorem n6689_0_0j7 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t7
private theorem n6689_0_0j8 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t8
private theorem n6689_0_0j9 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6689_0_0v (by simp) n6689_0_0t9
private theorem n6689_0_0j4 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6689_valid endpointValue6690_valid endpointPass6689_4
private theorem n6689_0_0j10 : SpanFeatureComponent (atomOwner ⟨6689,by decide⟩) 130 (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) (⟨148245313,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6689_valid endpointValue6690_valid endpointPass6689_10
theorem atomReplay6689 : Numerics.SpanFeatureBounds (atomOwner ⟨6689,by decide⟩) (atomSpan ⟨6689,by decide⟩) (atomLeft ⟨6689,by decide⟩) (atomRight ⟨6689,by decide⟩) := by
  have hs : atomSpan ⟨6689,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6689,by decide⟩ = (⟨1098103313,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6689,by decide⟩ = (⟨148245313,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6689_0_0j0
  · exact n6689_0_0j1
  · exact n6689_0_0j2
  · exact n6689_0_0j3
  · exact n6689_0_0j4
  · exact n6689_0_0j5
  · exact n6689_0_0j6
  · exact n6689_0_0j7
  · exact n6689_0_0j8
  · exact n6689_0_0j9
  · exact n6689_0_0j10
private theorem n6690_0_0j0 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t0
private theorem n6690_0_0j1 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t1
private theorem n6690_0_0j2 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t2
private theorem n6690_0_0j3 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t3
private theorem n6690_0_0j5 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t5
private theorem n6690_0_0j6 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6690_0_0v (fun _ => activeSpan130) n6690_0_0t6
private theorem n6690_0_0j7 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t7
private theorem n6690_0_0j8 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t8
private theorem n6690_0_0j9 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6690_0_0v (by simp) n6690_0_0t9
private theorem n6690_0_0j4 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6690_valid endpointValue6691_valid endpointPass6690_4
private theorem n6690_0_0j10 : SpanFeatureComponent (atomOwner ⟨6690,by decide⟩) 130 (⟨148245313,226492416,by decide,by decide⟩ : ℚ) (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6690_valid endpointValue6691_valid endpointPass6690_10
theorem atomReplay6690 : Numerics.SpanFeatureBounds (atomOwner ⟨6690,by decide⟩) (atomSpan ⟨6690,by decide⟩) (atomLeft ⟨6690,by decide⟩) (atomRight ⟨6690,by decide⟩) := by
  have hs : atomSpan ⟨6690,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6690,by decide⟩ = (⟨148245313,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6690,by decide⟩ = (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6690_0_0j0
  · exact n6690_0_0j1
  · exact n6690_0_0j2
  · exact n6690_0_0j3
  · exact n6690_0_0j4
  · exact n6690_0_0j5
  · exact n6690_0_0j6
  · exact n6690_0_0j7
  · exact n6690_0_0j8
  · exact n6690_0_0j9
  · exact n6690_0_0j10
private theorem n6691_0_0j0 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t0
private theorem n6691_0_0j1 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t1
private theorem n6691_0_0j2 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t2
private theorem n6691_0_0j3 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t3
private theorem n6691_0_0j5 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t5
private theorem n6691_0_0j6 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6691_0_0v (fun _ => activeSpan130) n6691_0_0t6
private theorem n6691_0_0j7 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t7
private theorem n6691_0_0j8 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t8
private theorem n6691_0_0j9 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6691_0_0v (by simp) n6691_0_0t9
private theorem n6691_0_0j4 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6691_valid endpointValue6692_valid endpointPass6691_4
private theorem n6691_0_0j10 : SpanFeatureComponent (atomOwner ⟨6691,by decide⟩) 130 (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) (⟨268099,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6691_valid endpointValue6692_valid endpointPass6691_10
theorem atomReplay6691 : Numerics.SpanFeatureBounds (atomOwner ⟨6691,by decide⟩) (atomSpan ⟨6691,by decide⟩) (atomLeft ⟨6691,by decide⟩) (atomRight ⟨6691,by decide⟩) := by
  have hs : atomSpan ⟨6691,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6691,by decide⟩ = (⟨29649334321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6691,by decide⟩ = (⟨268099,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6691_0_0j0
  · exact n6691_0_0j1
  · exact n6691_0_0j2
  · exact n6691_0_0j3
  · exact n6691_0_0j4
  · exact n6691_0_0j5
  · exact n6691_0_0j6
  · exact n6691_0_0j7
  · exact n6691_0_0j8
  · exact n6691_0_0j9
  · exact n6691_0_0j10
private theorem n6692_0_0j0 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t0
private theorem n6692_0_0j1 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t1
private theorem n6692_0_0j2 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t2
private theorem n6692_0_0j3 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t3
private theorem n6692_0_0j5 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t5
private theorem n6692_0_0j6 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6692_0_0v (fun _ => activeSpan130) n6692_0_0t6
private theorem n6692_0_0j7 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t7
private theorem n6692_0_0j8 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t8
private theorem n6692_0_0j9 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6692_0_0v (by simp) n6692_0_0t9
private theorem n6692_0_0j4 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6692_valid endpointValue6693_valid endpointPass6692_4
private theorem n6692_0_0j10 : SpanFeatureComponent (atomOwner ⟨6692,by decide⟩) 130 (⟨268099,409600,by decide,by decide⟩ : ℚ) (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6692_valid endpointValue6693_valid endpointPass6692_10
theorem atomReplay6692 : Numerics.SpanFeatureBounds (atomOwner ⟨6692,by decide⟩) (atomSpan ⟨6692,by decide⟩) (atomLeft ⟨6692,by decide⟩) (atomRight ⟨6692,by decide⟩) := by
  have hs : atomSpan ⟨6692,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6692,by decide⟩ = (⟨268099,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6692,by decide⟩ = (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6692_0_0j0
  · exact n6692_0_0j1
  · exact n6692_0_0j2
  · exact n6692_0_0j3
  · exact n6692_0_0j4
  · exact n6692_0_0j5
  · exact n6692_0_0j6
  · exact n6692_0_0j7
  · exact n6692_0_0j8
  · exact n6692_0_0j9
  · exact n6692_0_0j10
private theorem n6693_0_0j0 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t0
private theorem n6693_0_0j1 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t1
private theorem n6693_0_0j2 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t2
private theorem n6693_0_0j3 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t3
private theorem n6693_0_0j5 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t5
private theorem n6693_0_0j6 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6693_0_0v (fun _ => activeSpan130) n6693_0_0t6
private theorem n6693_0_0j7 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t7
private theorem n6693_0_0j8 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t8
private theorem n6693_0_0j9 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6693_0_0v (by simp) n6693_0_0t9
private theorem n6693_0_0j4 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6693_valid endpointValue6694_valid endpointPass6693_4
private theorem n6693_0_0j10 : SpanFeatureComponent (atomOwner ⟨6693,by decide⟩) 130 (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6693_valid endpointValue6694_valid endpointPass6693_10
theorem atomReplay6693 : Numerics.SpanFeatureBounds (atomOwner ⟨6693,by decide⟩) (atomSpan ⟨6693,by decide⟩) (atomLeft ⟨6693,by decide⟩) (atomRight ⟨6693,by decide⟩) := by
  have hs : atomSpan ⟨6693,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6693,by decide⟩ = (⟨5929974691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6693,by decide⟩ = (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6693_0_0j0
  · exact n6693_0_0j1
  · exact n6693_0_0j2
  · exact n6693_0_0j3
  · exact n6693_0_0j4
  · exact n6693_0_0j5
  · exact n6693_0_0j6
  · exact n6693_0_0j7
  · exact n6693_0_0j8
  · exact n6693_0_0j9
  · exact n6693_0_0j10
private theorem n6694_0_0j0 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t0
private theorem n6694_0_0j1 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t1
private theorem n6694_0_0j2 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t2
private theorem n6694_0_0j3 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t3
private theorem n6694_0_0j5 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t5
private theorem n6694_0_0j6 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6694_0_0v (fun _ => activeSpan130) n6694_0_0t6
private theorem n6694_0_0j7 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t7
private theorem n6694_0_0j8 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t8
private theorem n6694_0_0j9 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6694_0_0v (by simp) n6694_0_0t9
private theorem n6694_0_0j4 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6694_valid endpointValue6695_valid endpointPass6694_4
private theorem n6694_0_0j10 : SpanFeatureComponent (atomOwner ⟨6694,by decide⟩) 130 (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) (⟨219632643,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6694_valid endpointValue6695_valid endpointPass6694_10
theorem atomReplay6694 : Numerics.SpanFeatureBounds (atomOwner ⟨6694,by decide⟩) (atomSpan ⟨6694,by decide⟩) (atomLeft ⟨6694,by decide⟩) (atomRight ⟨6694,by decide⟩) := by
  have hs : atomSpan ⟨6694,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6694,by decide⟩ = (⟨3706267607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6694,by decide⟩ = (⟨219632643,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6694_0_0j0
  · exact n6694_0_0j1
  · exact n6694_0_0j2
  · exact n6694_0_0j3
  · exact n6694_0_0j4
  · exact n6694_0_0j5
  · exact n6694_0_0j6
  · exact n6694_0_0j7
  · exact n6694_0_0j8
  · exact n6694_0_0j9
  · exact n6694_0_0j10
private theorem n6695_0_0j0 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t0
private theorem n6695_0_0j1 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t1
private theorem n6695_0_0j2 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t2
private theorem n6695_0_0j3 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t3
private theorem n6695_0_0j5 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t5
private theorem n6695_0_0j6 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6695_0_0v (fun _ => activeSpan130) n6695_0_0t6
private theorem n6695_0_0j7 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t7
private theorem n6695_0_0j8 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t8
private theorem n6695_0_0j9 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6695_0_0v (by simp) n6695_0_0t9
private theorem n6695_0_0j4 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6695_valid endpointValue6696_valid endpointPass6695_4
private theorem n6695_0_0j10 : SpanFeatureComponent (atomOwner ⟨6695,by decide⟩) 130 (⟨219632643,335544320,by decide,by decide⟩ : ℚ) (⟨463291739,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6695_valid endpointValue6696_valid endpointPass6695_10
theorem atomReplay6695 : Numerics.SpanFeatureBounds (atomOwner ⟨6695,by decide⟩) (atomSpan ⟨6695,by decide⟩) (atomLeft ⟨6695,by decide⟩) (atomRight ⟨6695,by decide⟩) := by
  have hs : atomSpan ⟨6695,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6695,by decide⟩ = (⟨219632643,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6695,by decide⟩ = (⟨463291739,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6695_0_0j0
  · exact n6695_0_0j1
  · exact n6695_0_0j2
  · exact n6695_0_0j3
  · exact n6695_0_0j4
  · exact n6695_0_0j5
  · exact n6695_0_0j6
  · exact n6695_0_0j7
  · exact n6695_0_0j8
  · exact n6695_0_0j9
  · exact n6695_0_0j10
private theorem n6696_0_0j0 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t0
private theorem n6696_0_0j1 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t1
private theorem n6696_0_0j2 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t2
private theorem n6696_0_0j3 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t3
private theorem n6696_0_0j5 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t5
private theorem n6696_0_0j6 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6696_0_0v (fun _ => activeSpan130) n6696_0_0t6
private theorem n6696_0_0j7 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t7
private theorem n6696_0_0j8 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t8
private theorem n6696_0_0j9 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6696_0_0v (by simp) n6696_0_0t9
private theorem n6696_0_0j4 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6696_valid endpointValue6697_valid endpointPass6696_4
private theorem n6696_0_0j10 : SpanFeatureComponent (atomOwner ⟨6696,by decide⟩) 130 (⟨463291739,707788800,by decide,by decide⟩ : ℚ) (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6696_valid endpointValue6697_valid endpointPass6696_10
theorem atomReplay6696 : Numerics.SpanFeatureBounds (atomOwner ⟨6696,by decide⟩) (atomSpan ⟨6696,by decide⟩) (atomLeft ⟨6696,by decide⟩) (atomRight ⟨6696,by decide⟩) := by
  have hs : atomSpan ⟨6696,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6696,by decide⟩ = (⟨463291739,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6696,by decide⟩ = (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6696_0_0j0
  · exact n6696_0_0j1
  · exact n6696_0_0j2
  · exact n6696_0_0j3
  · exact n6696_0_0j4
  · exact n6696_0_0j5
  · exact n6696_0_0j6
  · exact n6696_0_0j7
  · exact n6696_0_0j8
  · exact n6696_0_0j9
  · exact n6696_0_0j10
private theorem n6697_0_0j0 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t0
private theorem n6697_0_0j1 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t1
private theorem n6697_0_0j2 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t2
private theorem n6697_0_0j3 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t3
private theorem n6697_0_0j5 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t5
private theorem n6697_0_0j6 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6697_0_0v (fun _ => activeSpan130) n6697_0_0t6
private theorem n6697_0_0j7 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t7
private theorem n6697_0_0j8 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t8
private theorem n6697_0_0j9 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6697_0_0v (by simp) n6697_0_0t9
private theorem n6697_0_0j4 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6697_valid endpointValue6698_valid endpointPass6697_4
private theorem n6697_0_0j10 : SpanFeatureComponent (atomOwner ⟨6697,by decide⟩) 130 (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) (⟨27454811,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6697_valid endpointValue6698_valid endpointPass6697_10
theorem atomReplay6697 : Numerics.SpanFeatureBounds (atomOwner ⟨6697,by decide⟩) (atomSpan ⟨6697,by decide⟩) (atomLeft ⟨6697,by decide⟩) (atomRight ⟨6697,by decide⟩) := by
  have hs : atomSpan ⟨6697,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6697,by decide⟩ = (⟨29650934323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6697,by decide⟩ = (⟨27454811,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6697_0_0j0
  · exact n6697_0_0j1
  · exact n6697_0_0j2
  · exact n6697_0_0j3
  · exact n6697_0_0j4
  · exact n6697_0_0j5
  · exact n6697_0_0j6
  · exact n6697_0_0j7
  · exact n6697_0_0j8
  · exact n6697_0_0j9
  · exact n6697_0_0j10
private theorem n6698_0_0j0 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t0
private theorem n6698_0_0j1 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t1
private theorem n6698_0_0j2 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t2
private theorem n6698_0_0j3 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t3
private theorem n6698_0_0j5 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t5
private theorem n6698_0_0j6 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6698_0_0v (fun _ => activeSpan130) n6698_0_0t6
private theorem n6698_0_0j7 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t7
private theorem n6698_0_0j8 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t8
private theorem n6698_0_0j9 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6698_0_0v (by simp) n6698_0_0t9
private theorem n6698_0_0j4 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6698_valid endpointValue6699_valid endpointPass6698_4
private theorem n6698_0_0j10 : SpanFeatureComponent (atomOwner ⟨6698,by decide⟩) 130 (⟨27454811,41943040,by decide,by decide⟩ : ℚ) (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6698_valid endpointValue6699_valid endpointPass6698_10
theorem atomReplay6698 : Numerics.SpanFeatureBounds (atomOwner ⟨6698,by decide⟩) (atomSpan ⟨6698,by decide⟩) (atomLeft ⟨6698,by decide⟩) (atomRight ⟨6698,by decide⟩) := by
  have hs : atomSpan ⟨6698,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6698,by decide⟩ = (⟨27454811,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6698,by decide⟩ = (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6698_0_0j0
  · exact n6698_0_0j1
  · exact n6698_0_0j2
  · exact n6698_0_0j3
  · exact n6698_0_0j4
  · exact n6698_0_0j5
  · exact n6698_0_0j6
  · exact n6698_0_0j7
  · exact n6698_0_0j8
  · exact n6698_0_0j9
  · exact n6698_0_0j10
private theorem n6699_0_0j0 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t0
private theorem n6699_0_0j1 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t1
private theorem n6699_0_0j2 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t2
private theorem n6699_0_0j3 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t3
private theorem n6699_0_0j5 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t5
private theorem n6699_0_0j6 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6699_0_0v (fun _ => activeSpan130) n6699_0_0t6
private theorem n6699_0_0j7 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t7
private theorem n6699_0_0j8 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t8
private theorem n6699_0_0j9 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6699_0_0v (by simp) n6699_0_0t9
private theorem n6699_0_0j4 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6699_valid endpointValue6700_valid endpointPass6699_4
private theorem n6699_0_0j10 : SpanFeatureComponent (atomOwner ⟨6699,by decide⟩) 130 (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) (⟨11582701,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6699_valid endpointValue6700_valid endpointPass6699_10
theorem atomReplay6699 : Numerics.SpanFeatureBounds (atomOwner ⟨6699,by decide⟩) (atomSpan ⟨6699,by decide⟩) (atomLeft ⟨6699,by decide⟩) (atomRight ⟨6699,by decide⟩) := by
  have hs : atomSpan ⟨6699,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6699,by decide⟩ = (⟨29651455961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6699,by decide⟩ = (⟨11582701,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6699_0_0j0
  · exact n6699_0_0j1
  · exact n6699_0_0j2
  · exact n6699_0_0j3
  · exact n6699_0_0j4
  · exact n6699_0_0j5
  · exact n6699_0_0j6
  · exact n6699_0_0j7
  · exact n6699_0_0j8
  · exact n6699_0_0j9
  · exact n6699_0_0j10
private theorem n6700_0_0j0 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t0
private theorem n6700_0_0j1 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t1
private theorem n6700_0_0j2 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t2
private theorem n6700_0_0j3 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t3
private theorem n6700_0_0j5 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t5
private theorem n6700_0_0j6 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6700_0_0v (fun _ => activeSpan130) n6700_0_0t6
private theorem n6700_0_0j7 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t7
private theorem n6700_0_0j8 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t8
private theorem n6700_0_0j9 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6700_0_0v (by simp) n6700_0_0t9
private theorem n6700_0_0j4 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6700_valid endpointValue6701_valid endpointPass6700_4
private theorem n6700_0_0j10 : SpanFeatureComponent (atomOwner ⟨6700,by decide⟩) 130 (⟨11582701,17694720,by decide,by decide⟩ : ℚ) (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6700_valid endpointValue6701_valid endpointPass6700_10
theorem atomReplay6700 : Numerics.SpanFeatureBounds (atomOwner ⟨6700,by decide⟩) (atomSpan ⟨6700,by decide⟩) (atomLeft ⟨6700,by decide⟩) (atomRight ⟨6700,by decide⟩) := by
  have hs : atomSpan ⟨6700,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6700,by decide⟩ = (⟨11582701,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6700,by decide⟩ = (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6700_0_0j0
  · exact n6700_0_0j1
  · exact n6700_0_0j2
  · exact n6700_0_0j3
  · exact n6700_0_0j4
  · exact n6700_0_0j5
  · exact n6700_0_0j6
  · exact n6700_0_0j7
  · exact n6700_0_0j8
  · exact n6700_0_0j9
  · exact n6700_0_0j10
private theorem n6701_0_0j0 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t0
private theorem n6701_0_0j1 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t1
private theorem n6701_0_0j2 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t2
private theorem n6701_0_0j3 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t3
private theorem n6701_0_0j5 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t5
private theorem n6701_0_0j6 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6701_0_0v (fun _ => activeSpan130) n6701_0_0t6
private theorem n6701_0_0j7 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t7
private theorem n6701_0_0j8 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t8
private theorem n6701_0_0j9 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6701_0_0v (by simp) n6701_0_0t9
private theorem n6701_0_0j4 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6701_valid endpointValue6702_valid endpointPass6701_4
private theorem n6701_0_0j10 : SpanFeatureComponent (atomOwner ⟨6701,by decide⟩) 130 (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6701_valid endpointValue6702_valid endpointPass6701_10
theorem atomReplay6701 : Numerics.SpanFeatureBounds (atomOwner ⟨6701,by decide⟩) (atomSpan ⟨6701,by decide⟩) (atomLeft ⟨6701,by decide⟩) (atomRight ⟨6701,by decide⟩) := by
  have hs : atomSpan ⟨6701,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6701,by decide⟩ = (⟨1098221173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6701,by decide⟩ = (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6701_0_0j0
  · exact n6701_0_0j1
  · exact n6701_0_0j2
  · exact n6701_0_0j3
  · exact n6701_0_0j4
  · exact n6701_0_0j5
  · exact n6701_0_0j6
  · exact n6701_0_0j7
  · exact n6701_0_0j8
  · exact n6701_0_0j9
  · exact n6701_0_0j10
private theorem n6702_0_0j0 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t0
private theorem n6702_0_0j1 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t1
private theorem n6702_0_0j2 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t2
private theorem n6702_0_0j3 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t3
private theorem n6702_0_0j5 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t5
private theorem n6702_0_0j6 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6702_0_0v (fun _ => activeSpan130) n6702_0_0t6
private theorem n6702_0_0j7 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t7
private theorem n6702_0_0j8 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t8
private theorem n6702_0_0j9 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6702_0_0v (by simp) n6702_0_0t9
private theorem n6702_0_0j4 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6702_valid endpointValue6703_valid endpointPass6702_4
private theorem n6702_0_0j10 : SpanFeatureComponent (atomOwner ⟨6702,by decide⟩) 130 (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6702_valid endpointValue6703_valid endpointPass6702_10
theorem atomReplay6702 : Numerics.SpanFeatureBounds (atomOwner ⟨6702,by decide⟩) (atomSpan ⟨6702,by decide⟩) (atomLeft ⟨6702,by decide⟩) (atomRight ⟨6702,by decide⟩) := by
  have hs : atomSpan ⟨6702,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6702,by decide⟩ = (⟨3706528411,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6702,by decide⟩ = (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6702_0_0j0
  · exact n6702_0_0j1
  · exact n6702_0_0j2
  · exact n6702_0_0j3
  · exact n6702_0_0j4
  · exact n6702_0_0j5
  · exact n6702_0_0j6
  · exact n6702_0_0j7
  · exact n6702_0_0j8
  · exact n6702_0_0j9
  · exact n6702_0_0j10
private theorem n6703_0_0j0 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t0
private theorem n6703_0_0j1 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t1
private theorem n6703_0_0j2 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t2
private theorem n6703_0_0j3 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t3
private theorem n6703_0_0j5 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t5
private theorem n6703_0_0j6 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6703_0_0v (fun _ => activeSpan130) n6703_0_0t6
private theorem n6703_0_0j7 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t7
private theorem n6703_0_0j8 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t8
private theorem n6703_0_0j9 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6703_0_0v (by simp) n6703_0_0t9
private theorem n6703_0_0j4 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6703_valid endpointValue6704_valid endpointPass6703_4
private theorem n6703_0_0j10 : SpanFeatureComponent (atomOwner ⟨6703,by decide⟩) 130 (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) (⟨17160147,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6703_valid endpointValue6704_valid endpointPass6703_10
theorem atomReplay6703 : Numerics.SpanFeatureBounds (atomOwner ⟨6703,by decide⟩) (atomSpan ⟨6703,by decide⟩) (atomLeft ⟨6703,by decide⟩) (atomRight ⟨6703,by decide⟩) := by
  have hs : atomSpan ⟨6703,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6703,by decide⟩ = (⟨5930496281,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6703,by decide⟩ = (⟨17160147,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6703_0_0j0
  · exact n6703_0_0j1
  · exact n6703_0_0j2
  · exact n6703_0_0j3
  · exact n6703_0_0j4
  · exact n6703_0_0j5
  · exact n6703_0_0j6
  · exact n6703_0_0j7
  · exact n6703_0_0j8
  · exact n6703_0_0j9
  · exact n6703_0_0j10
private theorem n6704_0_0j0 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t0
private theorem n6704_0_0j1 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t1
private theorem n6704_0_0j2 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t2
private theorem n6704_0_0j3 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t3
private theorem n6704_0_0j5 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t5
private theorem n6704_0_0j6 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6704_0_0v (fun _ => activeSpan130) n6704_0_0t6
private theorem n6704_0_0j7 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t7
private theorem n6704_0_0j8 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t8
private theorem n6704_0_0j9 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6704_0_0v (by simp) n6704_0_0t9
private theorem n6704_0_0j4 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6704_valid endpointValue6705_valid endpointPass6704_4
private theorem n6704_0_0j10 : SpanFeatureComponent (atomOwner ⟨6704,by decide⟩) 130 (⟨17160147,26214400,by decide,by decide⟩ : ℚ) (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6704_valid endpointValue6705_valid endpointPass6704_10
theorem atomReplay6704 : Numerics.SpanFeatureBounds (atomOwner ⟨6704,by decide⟩) (atomSpan ⟨6704,by decide⟩) (atomLeft ⟨6704,by decide⟩) (atomRight ⟨6704,by decide⟩) := by
  have hs : atomSpan ⟨6704,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6704,by decide⟩ = (⟨17160147,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6704,by decide⟩ = (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6704_0_0j0
  · exact n6704_0_0j1
  · exact n6704_0_0j2
  · exact n6704_0_0j3
  · exact n6704_0_0j4
  · exact n6704_0_0j5
  · exact n6704_0_0j6
  · exact n6704_0_0j7
  · exact n6704_0_0j8
  · exact n6704_0_0j9
  · exact n6704_0_0j10
private theorem n6705_0_0j0 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t0
private theorem n6705_0_0j1 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t1
private theorem n6705_0_0j2 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t2
private theorem n6705_0_0j3 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t3
private theorem n6705_0_0j5 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t5
private theorem n6705_0_0j6 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6705_0_0v (fun _ => activeSpan130) n6705_0_0t6
private theorem n6705_0_0j7 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t7
private theorem n6705_0_0j8 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t8
private theorem n6705_0_0j9 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6705_0_0v (by simp) n6705_0_0t9
private theorem n6705_0_0j4 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6705_valid endpointValue6706_valid endpointPass6705_4
private theorem n6705_0_0j10 : SpanFeatureComponent (atomOwner ⟨6705,by decide⟩) 130 (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6705_valid endpointValue6706_valid endpointPass6705_10
theorem atomReplay6705 : Numerics.SpanFeatureBounds (atomOwner ⟨6705,by decide⟩) (atomSpan ⟨6705,by decide⟩) (atomLeft ⟨6705,by decide⟩) (atomRight ⟨6705,by decide⟩) := by
  have hs : atomSpan ⟨6705,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6705,by decide⟩ = (⟨5930597023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6705,by decide⟩ = (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6705_0_0j0
  · exact n6705_0_0j1
  · exact n6705_0_0j2
  · exact n6705_0_0j3
  · exact n6705_0_0j4
  · exact n6705_0_0j5
  · exact n6705_0_0j6
  · exact n6705_0_0j7
  · exact n6705_0_0j8
  · exact n6705_0_0j9
  · exact n6705_0_0j10
private theorem n6706_0_0j0 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t0
private theorem n6706_0_0j1 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t1
private theorem n6706_0_0j2 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t2
private theorem n6706_0_0j3 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t3
private theorem n6706_0_0j5 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t5
private theorem n6706_0_0j6 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6706_0_0v (fun _ => activeSpan130) n6706_0_0t6
private theorem n6706_0_0j7 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t7
private theorem n6706_0_0j8 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t8
private theorem n6706_0_0j9 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6706_0_0v (by simp) n6706_0_0t9
private theorem n6706_0_0j4 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6706_valid endpointValue6707_valid endpointPass6706_4
private theorem n6706_0_0j10 : SpanFeatureComponent (atomOwner ⟨6706,by decide⟩) 130 (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6706_valid endpointValue6707_valid endpointPass6706_10
theorem atomReplay6706 : Numerics.SpanFeatureBounds (atomOwner ⟨6706,by decide⟩) (atomSpan ⟨6706,by decide⟩) (atomLeft ⟨6706,by decide⟩) (atomRight ⟨6706,by decide⟩) := by
  have hs : atomSpan ⟨6706,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6706,by decide⟩ = (⟨3706654337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6706,by decide⟩ = (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6706_0_0j0
  · exact n6706_0_0j1
  · exact n6706_0_0j2
  · exact n6706_0_0j3
  · exact n6706_0_0j4
  · exact n6706_0_0j5
  · exact n6706_0_0j6
  · exact n6706_0_0j7
  · exact n6706_0_0j8
  · exact n6706_0_0j9
  · exact n6706_0_0j10
private theorem n6707_0_0j0 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t0
private theorem n6707_0_0j1 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t1
private theorem n6707_0_0j2 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t2
private theorem n6707_0_0j3 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t3
private theorem n6707_0_0j5 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t5
private theorem n6707_0_0j6 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6707_0_0v (fun _ => activeSpan130) n6707_0_0t6
private theorem n6707_0_0j7 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t7
private theorem n6707_0_0j8 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t8
private theorem n6707_0_0j9 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6707_0_0v (by simp) n6707_0_0t9
private theorem n6707_0_0j4 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6707_valid endpointValue6708_valid endpointPass6707_4
private theorem n6707_0_0j10 : SpanFeatureComponent (atomOwner ⟨6707,by decide⟩) 130 (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) (⟨707,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6707_valid endpointValue6708_valid endpointPass6707_10
theorem atomReplay6707 : Numerics.SpanFeatureBounds (atomOwner ⟨6707,by decide⟩) (atomSpan ⟨6707,by decide⟩) (atomLeft ⟨6707,by decide⟩) (atomRight ⟨6707,by decide⟩) := by
  have hs : atomSpan ⟨6707,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6707,by decide⟩ = (⟨1098277139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6707,by decide⟩ = (⟨707,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6707_0_0j0
  · exact n6707_0_0j1
  · exact n6707_0_0j2
  · exact n6707_0_0j3
  · exact n6707_0_0j4
  · exact n6707_0_0j5
  · exact n6707_0_0j6
  · exact n6707_0_0j7
  · exact n6707_0_0j8
  · exact n6707_0_0j9
  · exact n6707_0_0j10
private theorem n6708_0_0j0 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t0
private theorem n6708_0_0j1 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t1
private theorem n6708_0_0j2 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t2
private theorem n6708_0_0j3 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t3
private theorem n6708_0_0j5 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t5
private theorem n6708_0_0j6 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6708_0_0v (fun _ => activeSpan130) n6708_0_0t6
private theorem n6708_0_0j7 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t7
private theorem n6708_0_0j8 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t8
private theorem n6708_0_0j9 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6708_0_0v (by simp) n6708_0_0t9
private theorem n6708_0_0j4 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6708_valid endpointValue6709_valid endpointPass6708_4
private theorem n6708_0_0j10 : SpanFeatureComponent (atomOwner ⟨6708,by decide⟩) 130 (⟨707,1080,by decide,by decide⟩ : ℚ) (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6708_valid endpointValue6709_valid endpointPass6708_10
theorem atomReplay6708 : Numerics.SpanFeatureBounds (atomOwner ⟨6708,by decide⟩) (atomSpan ⟨6708,by decide⟩) (atomLeft ⟨6708,by decide⟩) (atomRight ⟨6708,by decide⟩) := by
  have hs : atomSpan ⟨6708,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6708,by decide⟩ = (⟨707,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6708,by decide⟩ = (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6708_0_0j0
  · exact n6708_0_0j1
  · exact n6708_0_0j2
  · exact n6708_0_0j3
  · exact n6708_0_0j4
  · exact n6708_0_0j5
  · exact n6708_0_0j6
  · exact n6708_0_0j7
  · exact n6708_0_0j8
  · exact n6708_0_0j9
  · exact n6708_0_0j10
private theorem n6709_0_0j0 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t0
private theorem n6709_0_0j1 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t1
private theorem n6709_0_0j2 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t2
private theorem n6709_0_0j3 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t3
private theorem n6709_0_0j5 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t5
private theorem n6709_0_0j6 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6709_0_0v (fun _ => activeSpan130) n6709_0_0t6
private theorem n6709_0_0j7 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t7
private theorem n6709_0_0j8 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t8
private theorem n6709_0_0j9 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6709_0_0v (by simp) n6709_0_0t9
private theorem n6709_0_0j4 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6709_valid endpointValue6710_valid endpointPass6709_4
private theorem n6709_0_0j10 : SpanFeatureComponent (atomOwner ⟨6709,by decide⟩) 130 (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) (⟨27457609,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6709_valid endpointValue6710_valid endpointPass6709_10
theorem atomReplay6709 : Numerics.SpanFeatureBounds (atomOwner ⟨6709,by decide⟩) (atomSpan ⟨6709,by decide⟩) (atomLeft ⟨6709,by decide⟩) (atomRight ⟨6709,by decide⟩) := by
  have hs : atomSpan ⟨6709,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6709,by decide⟩ = (⟨29653974271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6709,by decide⟩ = (⟨27457609,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6709_0_0j0
  · exact n6709_0_0j1
  · exact n6709_0_0j2
  · exact n6709_0_0j3
  · exact n6709_0_0j4
  · exact n6709_0_0j5
  · exact n6709_0_0j6
  · exact n6709_0_0j7
  · exact n6709_0_0j8
  · exact n6709_0_0j9
  · exact n6709_0_0j10
private theorem n6710_0_0j0 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t0
private theorem n6710_0_0j1 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t1
private theorem n6710_0_0j2 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t2
private theorem n6710_0_0j3 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t3
private theorem n6710_0_0j5 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t5
private theorem n6710_0_0j6 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6710_0_0v (fun _ => activeSpan130) n6710_0_0t6
private theorem n6710_0_0j7 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t7
private theorem n6710_0_0j8 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t8
private theorem n6710_0_0j9 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6710_0_0v (by simp) n6710_0_0t9
private theorem n6710_0_0j4 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6710_valid endpointValue6711_valid endpointPass6710_4
private theorem n6710_0_0j10 : SpanFeatureComponent (atomOwner ⟨6710,by decide⟩) 130 (⟨27457609,41943040,by decide,by decide⟩ : ℚ) (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6710_valid endpointValue6711_valid endpointPass6710_10
theorem atomReplay6710 : Numerics.SpanFeatureBounds (atomOwner ⟨6710,by decide⟩) (atomSpan ⟨6710,by decide⟩) (atomLeft ⟨6710,by decide⟩) (atomRight ⟨6710,by decide⟩) := by
  have hs : atomSpan ⟨6710,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6710,by decide⟩ = (⟨27457609,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6710,by decide⟩ = (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6710_0_0j0
  · exact n6710_0_0j1
  · exact n6710_0_0j2
  · exact n6710_0_0j3
  · exact n6710_0_0j4
  · exact n6710_0_0j5
  · exact n6710_0_0j6
  · exact n6710_0_0j7
  · exact n6710_0_0j8
  · exact n6710_0_0j9
  · exact n6710_0_0j10
private theorem n6711_0_0j0 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t0
private theorem n6711_0_0j1 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t1
private theorem n6711_0_0j2 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t2
private theorem n6711_0_0j3 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t3
private theorem n6711_0_0j5 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t5
private theorem n6711_0_0j6 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6711_0_0v (fun _ => activeSpan130) n6711_0_0t6
private theorem n6711_0_0j7 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t7
private theorem n6711_0_0j8 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t8
private theorem n6711_0_0j9 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6711_0_0v (by simp) n6711_0_0t9
private theorem n6711_0_0j4 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6711_valid endpointValue6712_valid endpointPass6711_4
private theorem n6711_0_0j10 : SpanFeatureComponent (atomOwner ⟨6711,by decide⟩) 130 (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) (⟨463354687,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6711_valid endpointValue6712_valid endpointPass6711_10
theorem atomReplay6711 : Numerics.SpanFeatureBounds (atomOwner ⟨6711,by decide⟩) (atomSpan ⟨6711,by decide⟩) (atomLeft ⟨6711,by decide⟩) (atomRight ⟨6711,by decide⟩) := by
  have hs : atomSpan ⟨6711,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6711,by decide⟩ = (⟨29654459621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6711,by decide⟩ = (⟨463354687,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6711_0_0j0
  · exact n6711_0_0j1
  · exact n6711_0_0j2
  · exact n6711_0_0j3
  · exact n6711_0_0j4
  · exact n6711_0_0j5
  · exact n6711_0_0j6
  · exact n6711_0_0j7
  · exact n6711_0_0j8
  · exact n6711_0_0j9
  · exact n6711_0_0j10
private theorem n6712_0_0j0 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t0
private theorem n6712_0_0j1 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t1
private theorem n6712_0_0j2 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t2
private theorem n6712_0_0j3 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t3
private theorem n6712_0_0j5 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t5
private theorem n6712_0_0j6 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6712_0_0v (fun _ => activeSpan130) n6712_0_0t6
private theorem n6712_0_0j7 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t7
private theorem n6712_0_0j8 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t8
private theorem n6712_0_0j9 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6712_0_0v (by simp) n6712_0_0t9
private theorem n6712_0_0j4 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6712_valid endpointValue6713_valid endpointPass6712_4
private theorem n6712_0_0j10 : SpanFeatureComponent (atomOwner ⟨6712,by decide⟩) 130 (⟨463354687,707788800,by decide,by decide⟩ : ℚ) (⟨219666213,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6712_valid endpointValue6713_valid endpointPass6712_10
theorem atomReplay6712 : Numerics.SpanFeatureBounds (atomOwner ⟨6712,by decide⟩) (atomSpan ⟨6712,by decide⟩) (atomLeft ⟨6712,by decide⟩) (atomRight ⟨6712,by decide⟩) := by
  have hs : atomSpan ⟨6712,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6712,by decide⟩ = (⟨463354687,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6712,by decide⟩ = (⟨219666213,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6712_0_0j0
  · exact n6712_0_0j1
  · exact n6712_0_0j2
  · exact n6712_0_0j3
  · exact n6712_0_0j4
  · exact n6712_0_0j5
  · exact n6712_0_0j6
  · exact n6712_0_0j7
  · exact n6712_0_0j8
  · exact n6712_0_0j9
  · exact n6712_0_0j10
private theorem n6713_0_0j0 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t0
private theorem n6713_0_0j1 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t1
private theorem n6713_0_0j2 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t2
private theorem n6713_0_0j3 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t3
private theorem n6713_0_0j5 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t5
private theorem n6713_0_0j6 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6713_0_0v (fun _ => activeSpan130) n6713_0_0t6
private theorem n6713_0_0j7 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t7
private theorem n6713_0_0j8 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t8
private theorem n6713_0_0j9 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6713_0_0v (by simp) n6713_0_0t9
private theorem n6713_0_0j4 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6713_valid endpointValue6714_valid endpointPass6713_4
private theorem n6713_0_0j10 : SpanFeatureComponent (atomOwner ⟨6713,by decide⟩) 130 (⟨219666213,335544320,by decide,by decide⟩ : ℚ) (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6713_valid endpointValue6714_valid endpointPass6713_10
theorem atomReplay6713 : Numerics.SpanFeatureBounds (atomOwner ⟨6713,by decide⟩) (atomSpan ⟨6713,by decide⟩) (atomLeft ⟨6713,by decide⟩) (atomRight ⟨6713,by decide⟩) := by
  have hs : atomSpan ⟨6713,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6713,by decide⟩ = (⟨219666213,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6713,by decide⟩ = (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6713_0_0j0
  · exact n6713_0_0j1
  · exact n6713_0_0j2
  · exact n6713_0_0j3
  · exact n6713_0_0j4
  · exact n6713_0_0j5
  · exact n6713_0_0j6
  · exact n6713_0_0j7
  · exact n6713_0_0j8
  · exact n6713_0_0j9
  · exact n6713_0_0j10
private theorem n6714_0_0j0 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t0
private theorem n6714_0_0j1 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t1
private theorem n6714_0_0j2 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t2
private theorem n6714_0_0j3 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t3
private theorem n6714_0_0j5 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t5
private theorem n6714_0_0j6 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6714_0_0v (fun _ => activeSpan130) n6714_0_0t6
private theorem n6714_0_0j7 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t7
private theorem n6714_0_0j8 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t8
private theorem n6714_0_0j9 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6714_0_0v (by simp) n6714_0_0t9
private theorem n6714_0_0j4 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6714_valid endpointValue6715_valid endpointPass6714_4
private theorem n6714_0_0j10 : SpanFeatureComponent (atomOwner ⟨6714,by decide⟩) 130 (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6714_valid endpointValue6715_valid endpointPass6714_10
theorem atomReplay6714 : Numerics.SpanFeatureBounds (atomOwner ⟨6714,by decide⟩) (atomSpan ⟨6714,by decide⟩) (atomLeft ⟨6714,by decide⟩) (atomRight ⟨6714,by decide⟩) := by
  have hs : atomSpan ⟨6714,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6714,by decide⟩ = (⟨3706896997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6714,by decide⟩ = (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6714_0_0j0
  · exact n6714_0_0j1
  · exact n6714_0_0j2
  · exact n6714_0_0j3
  · exact n6714_0_0j4
  · exact n6714_0_0j5
  · exact n6714_0_0j6
  · exact n6714_0_0j7
  · exact n6714_0_0j8
  · exact n6714_0_0j9
  · exact n6714_0_0j10
private theorem n6715_0_0j0 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t0
private theorem n6715_0_0j1 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t1
private theorem n6715_0_0j2 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t2
private theorem n6715_0_0j3 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t3
private theorem n6715_0_0j5 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t5
private theorem n6715_0_0j6 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6715_0_0v (fun _ => activeSpan130) n6715_0_0t6
private theorem n6715_0_0j7 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t7
private theorem n6715_0_0j8 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t8
private theorem n6715_0_0j9 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6715_0_0v (by simp) n6715_0_0t9
private theorem n6715_0_0j4 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6715_valid endpointValue6716_valid endpointPass6715_4
private theorem n6715_0_0j10 : SpanFeatureComponent (atomOwner ⟨6715,by decide⟩) 130 (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) (⟨2145229,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6715_valid endpointValue6716_valid endpointPass6715_10
theorem atomReplay6715 : Numerics.SpanFeatureBounds (atomOwner ⟨6715,by decide⟩) (atomSpan ⟨6715,by decide⟩) (atomLeft ⟨6715,by decide⟩) (atomRight ⟨6715,by decide⟩) := by
  have hs : atomSpan ⟨6715,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6715,by decide⟩ = (⟨1186216465,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6715,by decide⟩ = (⟨2145229,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6715_0_0j0
  · exact n6715_0_0j1
  · exact n6715_0_0j2
  · exact n6715_0_0j3
  · exact n6715_0_0j4
  · exact n6715_0_0j5
  · exact n6715_0_0j6
  · exact n6715_0_0j7
  · exact n6715_0_0j8
  · exact n6715_0_0j9
  · exact n6715_0_0j10
private theorem n6716_0_0j0 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t0
private theorem n6716_0_0j1 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t1
private theorem n6716_0_0j2 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t2
private theorem n6716_0_0j3 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t3
private theorem n6716_0_0j5 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t5
private theorem n6716_0_0j6 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6716_0_0v (fun _ => activeSpan130) n6716_0_0t6
private theorem n6716_0_0j7 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t7
private theorem n6716_0_0j8 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t8
private theorem n6716_0_0j9 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6716_0_0v (by simp) n6716_0_0t9
private theorem n6716_0_0j4 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6716_valid endpointValue6717_valid endpointPass6716_4
private theorem n6716_0_0j10 : SpanFeatureComponent (atomOwner ⟨6716,by decide⟩) 130 (⟨2145229,3276800,by decide,by decide⟩ : ℚ) (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6716_valid endpointValue6717_valid endpointPass6716_10
theorem atomReplay6716 : Numerics.SpanFeatureBounds (atomOwner ⟨6716,by decide⟩) (atomSpan ⟨6716,by decide⟩) (atomLeft ⟨6716,by decide⟩) (atomRight ⟨6716,by decide⟩) := by
  have hs : atomSpan ⟨6716,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6716,by decide⟩ = (⟨2145229,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6716,by decide⟩ = (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6716_0_0j0
  · exact n6716_0_0j1
  · exact n6716_0_0j2
  · exact n6716_0_0j3
  · exact n6716_0_0j4
  · exact n6716_0_0j5
  · exact n6716_0_0j6
  · exact n6716_0_0j7
  · exact n6716_0_0j8
  · exact n6716_0_0j9
  · exact n6716_0_0j10
private theorem n6717_0_0j0 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t0
private theorem n6717_0_0j1 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t1
private theorem n6717_0_0j2 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t2
private theorem n6717_0_0j3 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t3
private theorem n6717_0_0j5 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t5
private theorem n6717_0_0j6 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6717_0_0v (fun _ => activeSpan130) n6717_0_0t6
private theorem n6717_0_0j7 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t7
private theorem n6717_0_0j8 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t8
private theorem n6717_0_0j9 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6717_0_0v (by simp) n6717_0_0t9
private theorem n6717_0_0j4 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6717_valid endpointValue6718_valid endpointPass6717_4
private theorem n6717_0_0j10 : SpanFeatureComponent (atomOwner ⟨6717,by decide⟩) 130 (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6717_valid endpointValue6718_valid endpointPass6717_10
theorem atomReplay6717 : Numerics.SpanFeatureBounds (atomOwner ⟨6717,by decide⟩) (atomSpan ⟨6717,by decide⟩) (atomLeft ⟨6717,by decide⟩) (atomRight ⟨6717,by decide⟩) := by
  have hs : atomSpan ⟨6717,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6717,by decide⟩ = (⟨29655878183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6717,by decide⟩ = (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6717_0_0j0
  · exact n6717_0_0j1
  · exact n6717_0_0j2
  · exact n6717_0_0j3
  · exact n6717_0_0j4
  · exact n6717_0_0j5
  · exact n6717_0_0j6
  · exact n6717_0_0j7
  · exact n6717_0_0j8
  · exact n6717_0_0j9
  · exact n6717_0_0j10
private theorem n6718_0_0j0 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t0
private theorem n6718_0_0j1 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t1
private theorem n6718_0_0j2 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t2
private theorem n6718_0_0j3 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t3
private theorem n6718_0_0j5 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t5
private theorem n6718_0_0j6 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6718_0_0v (fun _ => activeSpan130) n6718_0_0t6
private theorem n6718_0_0j7 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t7
private theorem n6718_0_0j8 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t8
private theorem n6718_0_0j9 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6718_0_0v (by simp) n6718_0_0t9
private theorem n6718_0_0j4 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6718_valid endpointValue6719_valid endpointPass6718_4
private theorem n6718_0_0j10 : SpanFeatureComponent (atomOwner ⟨6718,by decide⟩) 130 (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6718_valid endpointValue6719_valid endpointPass6718_10
theorem atomReplay6718 : Numerics.SpanFeatureBounds (atomOwner ⟨6718,by decide⟩) (atomSpan ⟨6718,by decide⟩) (atomLeft ⟨6718,by decide⟩) (atomRight ⟨6718,by decide⟩) := by
  have hs : atomSpan ⟨6718,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6718,by decide⟩ = (⟨741402727,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6718,by decide⟩ = (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6718_0_0j0
  · exact n6718_0_0j1
  · exact n6718_0_0j2
  · exact n6718_0_0j3
  · exact n6718_0_0j4
  · exact n6718_0_0j5
  · exact n6718_0_0j6
  · exact n6718_0_0j7
  · exact n6718_0_0j8
  · exact n6718_0_0j9
  · exact n6718_0_0j10
private theorem n6719_0_0j0 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t0
private theorem n6719_0_0j1 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t1
private theorem n6719_0_0j2 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t2
private theorem n6719_0_0j3 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t3
private theorem n6719_0_0j5 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t5
private theorem n6719_0_0j6 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6719_0_0v (fun _ => activeSpan130) n6719_0_0t6
private theorem n6719_0_0j7 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t7
private theorem n6719_0_0j8 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t8
private theorem n6719_0_0j9 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6719_0_0v (by simp) n6719_0_0t9
private theorem n6719_0_0j4 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6719_valid endpointValue6720_valid endpointPass6719_4
private theorem n6719_0_0j10 : SpanFeatureComponent (atomOwner ⟨6719,by decide⟩) 130 (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) (⟨92676769,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6719_valid endpointValue6720_valid endpointPass6719_10
theorem atomReplay6719 : Numerics.SpanFeatureBounds (atomOwner ⟨6719,by decide⟩) (atomSpan ⟨6719,by decide⟩) (atomLeft ⟨6719,by decide⟩) (atomRight ⟨6719,by decide⟩) := by
  have hs : atomSpan ⟨6719,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6719,by decide⟩ = (⟨1098382903,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6719,by decide⟩ = (⟨92676769,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6719_0_0j0
  · exact n6719_0_0j1
  · exact n6719_0_0j2
  · exact n6719_0_0j3
  · exact n6719_0_0j4
  · exact n6719_0_0j5
  · exact n6719_0_0j6
  · exact n6719_0_0j7
  · exact n6719_0_0j8
  · exact n6719_0_0j9
  · exact n6719_0_0j10

theorem replayPart209 : CoversIndices AtomReplayed 6688 6720 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6688 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6688
  · intro h
    exact atomReplay6689
  · intro h
    exact atomReplay6690
  · intro h
    exact atomReplay6691
  · intro h
    exact atomReplay6692
  · intro h
    exact atomReplay6693
  · intro h
    exact atomReplay6694
  · intro h
    exact atomReplay6695
  · intro h
    exact atomReplay6696
  · intro h
    exact atomReplay6697
  · intro h
    exact atomReplay6698
  · intro h
    exact atomReplay6699
  · intro h
    exact atomReplay6700
  · intro h
    exact atomReplay6701
  · intro h
    exact atomReplay6702
  · intro h
    exact atomReplay6703
  · intro h
    exact atomReplay6704
  · intro h
    exact atomReplay6705
  · intro h
    exact atomReplay6706
  · intro h
    exact atomReplay6707
  · intro h
    exact atomReplay6708
  · intro h
    exact atomReplay6709
  · intro h
    exact atomReplay6710
  · intro h
    exact atomReplay6711
  · intro h
    exact atomReplay6712
  · intro h
    exact atomReplay6713
  · intro h
    exact atomReplay6714
  · intro h
    exact atomReplay6715
  · intro h
    exact atomReplay6716
  · intro h
    exact atomReplay6717
  · intro h
    exact atomReplay6718
  · intro h
    exact atomReplay6719
end Frankl.CertificateFeature
