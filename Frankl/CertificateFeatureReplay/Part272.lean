import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part272
import Frankl.CertificateFeatureReplay.Part270
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8704_0_0j0 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t0
private theorem n8704_0_0j1 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t1
private theorem n8704_0_0j2 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t2
private theorem n8704_0_0j3 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t3
private theorem n8704_0_0j5 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t5
private theorem n8704_0_0j6 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8704_0_0v (fun _ => activeSpan134) n8704_0_0t6
private theorem n8704_0_0j7 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t7
private theorem n8704_0_0j8 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t8
private theorem n8704_0_0j9 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8704_0_0v (by simp) n8704_0_0t9
private theorem n8704_0_0j4 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8704_valid endpointValue8705_valid endpointPass8704_4
private theorem n8704_0_0j10 : SpanFeatureComponent (atomOwner ⟨8704,by decide⟩) 134 (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) (⟨94958467,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8704_valid endpointValue8705_valid endpointPass8704_10
theorem atomReplay8704 : Numerics.SpanFeatureBounds (atomOwner ⟨8704,by decide⟩) (atomSpan ⟨8704,by decide⟩) (atomLeft ⟨8704,by decide⟩) (atomRight ⟨8704,by decide⟩) := by
  have hs : atomSpan ⟨8704,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8704,by decide⟩ = (⟨1125421247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8704,by decide⟩ = (⟨94958467,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8704_0_0j0
  · exact n8704_0_0j1
  · exact n8704_0_0j2
  · exact n8704_0_0j3
  · exact n8704_0_0j4
  · exact n8704_0_0j5
  · exact n8704_0_0j6
  · exact n8704_0_0j7
  · exact n8704_0_0j8
  · exact n8704_0_0j9
  · exact n8704_0_0j10
private theorem n8705_0_0j0 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t0
private theorem n8705_0_0j1 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t1
private theorem n8705_0_0j2 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t2
private theorem n8705_0_0j3 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t3
private theorem n8705_0_0j5 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t5
private theorem n8705_0_0j6 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8705_0_0v (fun _ => activeSpan134) n8705_0_0t6
private theorem n8705_0_0j7 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t7
private theorem n8705_0_0j8 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t8
private theorem n8705_0_0j9 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8705_0_0v (by simp) n8705_0_0t9
private theorem n8705_0_0j4 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8705_valid endpointValue8706_valid endpointPass8705_4
private theorem n8705_0_0j10 : SpanFeatureComponent (atomOwner ⟨8705,by decide⟩) 134 (⟨94958467,141557760,by decide,by decide⟩ : ℚ) (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8705_valid endpointValue8706_valid endpointPass8705_10
theorem atomReplay8705 : Numerics.SpanFeatureBounds (atomOwner ⟨8705,by decide⟩) (atomSpan ⟨8705,by decide⟩) (atomLeft ⟨8705,by decide⟩) (atomRight ⟨8705,by decide⟩) := by
  have hs : atomSpan ⟨8705,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8705,by decide⟩ = (⟨94958467,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8705,by decide⟩ = (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8705_0_0j0
  · exact n8705_0_0j1
  · exact n8705_0_0j2
  · exact n8705_0_0j3
  · exact n8705_0_0j4
  · exact n8705_0_0j5
  · exact n8705_0_0j6
  · exact n8705_0_0j7
  · exact n8705_0_0j8
  · exact n8705_0_0j9
  · exact n8705_0_0j10
private theorem n8706_0_0j0 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t0
private theorem n8706_0_0j1 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t1
private theorem n8706_0_0j2 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t2
private theorem n8706_0_0j3 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t3
private theorem n8706_0_0j5 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t5
private theorem n8706_0_0j6 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8706_0_0v (fun _ => activeSpan134) n8706_0_0t6
private theorem n8706_0_0j7 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t7
private theorem n8706_0_0j8 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t8
private theorem n8706_0_0j9 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8706_0_0v (by simp) n8706_0_0t9
private theorem n8706_0_0j4 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8706_valid endpointValue8707_valid endpointPass8706_4
private theorem n8706_0_0j10 : SpanFeatureComponent (atomOwner ⟨8706,by decide⟩) 134 (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) (⟨28136467,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8706_valid endpointValue8707_valid endpointPass8706_10
theorem atomReplay8706 : Numerics.SpanFeatureBounds (atomOwner ⟨8706,by decide⟩) (atomSpan ⟨8706,by decide⟩) (atomLeft ⟨8706,by decide⟩) (atomRight ⟨8706,by decide⟩) := by
  have hs : atomSpan ⟨8706,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8706,by decide⟩ = (⟨30387046339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8706,by decide⟩ = (⟨28136467,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8706_0_0j0
  · exact n8706_0_0j1
  · exact n8706_0_0j2
  · exact n8706_0_0j3
  · exact n8706_0_0j4
  · exact n8706_0_0j5
  · exact n8706_0_0j6
  · exact n8706_0_0j7
  · exact n8706_0_0j8
  · exact n8706_0_0j9
  · exact n8706_0_0j10
private theorem n8707_0_0j0 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t0
private theorem n8707_0_0j1 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t1
private theorem n8707_0_0j2 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t2
private theorem n8707_0_0j3 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t3
private theorem n8707_0_0j5 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t5
private theorem n8707_0_0j6 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8707_0_0v (fun _ => activeSpan134) n8707_0_0t6
private theorem n8707_0_0j7 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t7
private theorem n8707_0_0j8 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t8
private theorem n8707_0_0j9 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8707_0_0v (by simp) n8707_0_0t9
private theorem n8707_0_0j4 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8707_valid endpointValue8708_valid endpointPass8707_4
private theorem n8707_0_0j10 : SpanFeatureComponent (atomOwner ⟨8707,by decide⟩) 134 (⟨28136467,41943040,by decide,by decide⟩ : ℚ) (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8707_valid endpointValue8708_valid endpointPass8707_10
theorem atomReplay8707 : Numerics.SpanFeatureBounds (atomOwner ⟨8707,by decide⟩) (atomSpan ⟨8707,by decide⟩) (atomLeft ⟨8707,by decide⟩) (atomRight ⟨8707,by decide⟩) := by
  have hs : atomSpan ⟨8707,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8707,by decide⟩ = (⟨28136467,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8707,by decide⟩ = (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8707_0_0j0
  · exact n8707_0_0j1
  · exact n8707_0_0j2
  · exact n8707_0_0j3
  · exact n8707_0_0j4
  · exact n8707_0_0j5
  · exact n8707_0_0j6
  · exact n8707_0_0j7
  · exact n8707_0_0j8
  · exact n8707_0_0j9
  · exact n8707_0_0j10
private theorem n8708_0_0j0 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t0
private theorem n8708_0_0j1 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t1
private theorem n8708_0_0j2 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t2
private theorem n8708_0_0j3 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t3
private theorem n8708_0_0j5 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t5
private theorem n8708_0_0j6 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8708_0_0v (fun _ => activeSpan134) n8708_0_0t6
private theorem n8708_0_0j7 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t7
private theorem n8708_0_0j8 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t8
private theorem n8708_0_0j9 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8708_0_0v (by simp) n8708_0_0t9
private theorem n8708_0_0j4 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8708_valid endpointValue8709_valid endpointPass8708_4
private theorem n8708_0_0j10 : SpanFeatureComponent (atomOwner ⟨8708,by decide⟩) 134 (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) (⟨59351687,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8708_valid endpointValue8709_valid endpointPass8708_10
theorem atomReplay8708 : Numerics.SpanFeatureBounds (atomOwner ⟨8708,by decide⟩) (atomSpan ⟨8708,by decide⟩) (atomLeft ⟨8708,by decide⟩) (atomRight ⟨8708,by decide⟩) := by
  have hs : atomSpan ⟨8708,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8708,by decide⟩ = (⟨30387723497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8708,by decide⟩ = (⟨59351687,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8708_0_0j0
  · exact n8708_0_0j1
  · exact n8708_0_0j2
  · exact n8708_0_0j3
  · exact n8708_0_0j4
  · exact n8708_0_0j5
  · exact n8708_0_0j6
  · exact n8708_0_0j7
  · exact n8708_0_0j8
  · exact n8708_0_0j9
  · exact n8708_0_0j10
private theorem n8709_0_0j0 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t0
private theorem n8709_0_0j1 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t1
private theorem n8709_0_0j2 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t2
private theorem n8709_0_0j3 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t3
private theorem n8709_0_0j5 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t5
private theorem n8709_0_0j6 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8709_0_0v (fun _ => activeSpan134) n8709_0_0t6
private theorem n8709_0_0j7 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t7
private theorem n8709_0_0j8 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t8
private theorem n8709_0_0j9 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8709_0_0v (by simp) n8709_0_0t9
private theorem n8709_0_0j4 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8709_valid endpointValue8710_valid endpointPass8709_4
private theorem n8709_0_0j10 : SpanFeatureComponent (atomOwner ⟨8709,by decide⟩) 134 (⟨59351687,88473600,by decide,by decide⟩ : ℚ) (⟨225099297,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8709_valid endpointValue8710_valid endpointPass8709_10
theorem atomReplay8709 : Numerics.SpanFeatureBounds (atomOwner ⟨8709,by decide⟩) (atomSpan ⟨8709,by decide⟩) (atomLeft ⟨8709,by decide⟩) (atomRight ⟨8709,by decide⟩) := by
  have hs : atomSpan ⟨8709,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8709,by decide⟩ = (⟨59351687,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8709,by decide⟩ = (⟨225099297,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8709_0_0j0
  · exact n8709_0_0j1
  · exact n8709_0_0j2
  · exact n8709_0_0j3
  · exact n8709_0_0j4
  · exact n8709_0_0j5
  · exact n8709_0_0j6
  · exact n8709_0_0j7
  · exact n8709_0_0j8
  · exact n8709_0_0j9
  · exact n8709_0_0j10
private theorem n8710_0_0j0 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t0
private theorem n8710_0_0j1 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t1
private theorem n8710_0_0j2 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t2
private theorem n8710_0_0j3 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t3
private theorem n8710_0_0j5 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t5
private theorem n8710_0_0j6 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8710_0_0v (fun _ => activeSpan134) n8710_0_0t6
private theorem n8710_0_0j7 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t7
private theorem n8710_0_0j8 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t8
private theorem n8710_0_0j9 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8710_0_0v (by simp) n8710_0_0t9
private theorem n8710_0_0j4 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8710_valid endpointValue8711_valid endpointPass8710_4
private theorem n8710_0_0j10 : SpanFeatureComponent (atomOwner ⟨8710,by decide⟩) 134 (⟨225099297,335544320,by decide,by decide⟩ : ℚ) (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8710_valid endpointValue8711_valid endpointPass8710_10
theorem atomReplay8710 : Numerics.SpanFeatureBounds (atomOwner ⟨8710,by decide⟩) (atomSpan ⟨8710,by decide⟩) (atomLeft ⟨8710,by decide⟩) (atomRight ⟨8710,by decide⟩) := by
  have hs : atomSpan ⟨8710,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8710,by decide⟩ = (⟨225099297,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8710,by decide⟩ = (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8710_0_0j0
  · exact n8710_0_0j1
  · exact n8710_0_0j2
  · exact n8710_0_0j3
  · exact n8710_0_0j4
  · exact n8710_0_0j5
  · exact n8710_0_0j6
  · exact n8710_0_0j7
  · exact n8710_0_0j8
  · exact n8710_0_0j9
  · exact n8710_0_0j10
private theorem n8711_0_0j0 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t0
private theorem n8711_0_0j1 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t1
private theorem n8711_0_0j2 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t2
private theorem n8711_0_0j3 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t3
private theorem n8711_0_0j5 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t5
private theorem n8711_0_0j6 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8711_0_0v (fun _ => activeSpan134) n8711_0_0t6
private theorem n8711_0_0j7 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t7
private theorem n8711_0_0j8 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t8
private theorem n8711_0_0j9 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8711_0_0v (by simp) n8711_0_0t9
private theorem n8711_0_0j4 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8711_valid endpointValue8712_valid endpointPass8711_4
private theorem n8711_0_0j10 : SpanFeatureComponent (atomOwner ⟨8711,by decide⟩) 134 (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8711_valid endpointValue8712_valid endpointPass8711_10
theorem atomReplay8711 : Numerics.SpanFeatureBounds (atomOwner ⟨8711,by decide⟩) (atomSpan ⟨8711,by decide⟩) (atomLeft ⟨8711,by decide⟩) (atomRight ⟨8711,by decide⟩) := by
  have hs : atomSpan ⟨8711,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8711,by decide⟩ = (⟨3798593443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8711,by decide⟩ = (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8711_0_0j0
  · exact n8711_0_0j1
  · exact n8711_0_0j2
  · exact n8711_0_0j3
  · exact n8711_0_0j4
  · exact n8711_0_0j5
  · exact n8711_0_0j6
  · exact n8711_0_0j7
  · exact n8711_0_0j8
  · exact n8711_0_0j9
  · exact n8711_0_0j10
private theorem n8712_0_0j0 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t0
private theorem n8712_0_0j1 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t1
private theorem n8712_0_0j2 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t2
private theorem n8712_0_0j3 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t3
private theorem n8712_0_0j5 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t5
private theorem n8712_0_0j6 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8712_0_0v (fun _ => activeSpan134) n8712_0_0t6
private theorem n8712_0_0j7 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t7
private theorem n8712_0_0j8 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t8
private theorem n8712_0_0j9 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8712_0_0v (by simp) n8712_0_0t9
private theorem n8712_0_0j4 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8712_valid endpointValue8713_valid endpointPass8712_4
private theorem n8712_0_0j10 : SpanFeatureComponent (atomOwner ⟨8712,by decide⟩) 134 (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) (⟨17586479,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8712_valid endpointValue8713_valid endpointPass8712_10
theorem atomReplay8712 : Numerics.SpanFeatureBounds (atomOwner ⟨8712,by decide⟩) (atomSpan ⟨8712,by decide⟩) (atomLeft ⟨8712,by decide⟩) (atomRight ⟨8712,by decide⟩) := by
  have hs : atomSpan ⟨8712,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8712,by decide⟩ = (⟨6077818217,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8712,by decide⟩ = (⟨17586479,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8712_0_0j0
  · exact n8712_0_0j1
  · exact n8712_0_0j2
  · exact n8712_0_0j3
  · exact n8712_0_0j4
  · exact n8712_0_0j5
  · exact n8712_0_0j6
  · exact n8712_0_0j7
  · exact n8712_0_0j8
  · exact n8712_0_0j9
  · exact n8712_0_0j10
private theorem n8713_0_0j0 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t0
private theorem n8713_0_0j1 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t1
private theorem n8713_0_0j2 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t2
private theorem n8713_0_0j3 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t3
private theorem n8713_0_0j5 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t5
private theorem n8713_0_0j6 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8713_0_0v (fun _ => activeSpan134) n8713_0_0t6
private theorem n8713_0_0j7 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t7
private theorem n8713_0_0j8 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t8
private theorem n8713_0_0j9 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8713_0_0v (by simp) n8713_0_0t9
private theorem n8713_0_0j4 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8713_valid endpointValue8714_valid endpointPass8713_4
private theorem n8713_0_0j10 : SpanFeatureComponent (atomOwner ⟨8713,by decide⟩) 134 (⟨17586479,26214400,by decide,by decide⟩ : ℚ) (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8713_valid endpointValue8714_valid endpointPass8713_10
theorem atomReplay8713 : Numerics.SpanFeatureBounds (atomOwner ⟨8713,by decide⟩) (atomSpan ⟨8713,by decide⟩) (atomLeft ⟨8713,by decide⟩) (atomRight ⟨8713,by decide⟩) := by
  have hs : atomSpan ⟨8713,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8713,by decide⟩ = (⟨17586479,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8713,by decide⟩ = (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8713_0_0j0
  · exact n8713_0_0j1
  · exact n8713_0_0j2
  · exact n8713_0_0j3
  · exact n8713_0_0j4
  · exact n8713_0_0j5
  · exact n8713_0_0j6
  · exact n8713_0_0j7
  · exact n8713_0_0j8
  · exact n8713_0_0j9
  · exact n8713_0_0j10
private theorem n8714_0_0j0 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t0
private theorem n8714_0_0j1 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t1
private theorem n8714_0_0j2 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t2
private theorem n8714_0_0j3 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t3
private theorem n8714_0_0j5 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t5
private theorem n8714_0_0j6 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8714_0_0v (fun _ => activeSpan134) n8714_0_0t6
private theorem n8714_0_0j7 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t7
private theorem n8714_0_0j8 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t8
private theorem n8714_0_0j9 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8714_0_0v (by simp) n8714_0_0t9
private theorem n8714_0_0j4 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8714_valid endpointValue8715_valid endpointPass8714_4
private theorem n8714_0_0j10 : SpanFeatureComponent (atomOwner ⟨8714,by decide⟩) 134 (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) (⟨151950641,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8714_valid endpointValue8715_valid endpointPass8714_10
theorem atomReplay8714 : Numerics.SpanFeatureBounds (atomOwner ⟨8714,by decide⟩) (atomSpan ⟨8714,by decide⟩) (atomLeft ⟨8714,by decide⟩) (atomRight ⟨8714,by decide⟩) := by
  have hs : atomSpan ⟨8714,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8714,by decide⟩ = (⟨30389781419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8714,by decide⟩ = (⟨151950641,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8714_0_0j0
  · exact n8714_0_0j1
  · exact n8714_0_0j2
  · exact n8714_0_0j3
  · exact n8714_0_0j4
  · exact n8714_0_0j5
  · exact n8714_0_0j6
  · exact n8714_0_0j7
  · exact n8714_0_0j8
  · exact n8714_0_0j9
  · exact n8714_0_0j10
private theorem n8715_0_0j0 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t0
private theorem n8715_0_0j1 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t1
private theorem n8715_0_0j2 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t2
private theorem n8715_0_0j3 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t3
private theorem n8715_0_0j5 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t5
private theorem n8715_0_0j6 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8715_0_0v (fun _ => activeSpan134) n8715_0_0t6
private theorem n8715_0_0j7 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t7
private theorem n8715_0_0j8 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t8
private theorem n8715_0_0j9 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8715_0_0v (by simp) n8715_0_0t9
private theorem n8715_0_0j4 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8715_valid endpointValue8716_valid endpointPass8715_4
private theorem n8715_0_0j10 : SpanFeatureComponent (atomOwner ⟨8715,by decide⟩) 134 (⟨151950641,226492416,by decide,by decide⟩ : ℚ) (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8715_valid endpointValue8716_valid endpointPass8715_10
theorem atomReplay8715 : Numerics.SpanFeatureBounds (atomOwner ⟨8715,by decide⟩) (atomSpan ⟨8715,by decide⟩) (atomLeft ⟨8715,by decide⟩) (atomRight ⟨8715,by decide⟩) := by
  have hs : atomSpan ⟨8715,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8715,by decide⟩ = (⟨151950641,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8715,by decide⟩ = (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8715_0_0j0
  · exact n8715_0_0j1
  · exact n8715_0_0j2
  · exact n8715_0_0j3
  · exact n8715_0_0j4
  · exact n8715_0_0j5
  · exact n8715_0_0j6
  · exact n8715_0_0j7
  · exact n8715_0_0j8
  · exact n8715_0_0j9
  · exact n8715_0_0j10
private theorem n8716_0_0j0 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t0
private theorem n8716_0_0j1 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t1
private theorem n8716_0_0j2 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t2
private theorem n8716_0_0j3 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t3
private theorem n8716_0_0j5 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t5
private theorem n8716_0_0j6 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8716_0_0v (fun _ => activeSpan134) n8716_0_0t6
private theorem n8716_0_0j7 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t7
private theorem n8716_0_0j8 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t8
private theorem n8716_0_0j9 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8716_0_0v (by simp) n8716_0_0t9
private theorem n8716_0_0j4 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8716_valid endpointValue8717_valid endpointPass8716_4
private theorem n8716_0_0j10 : SpanFeatureComponent (atomOwner ⟨8716,by decide⟩) 134 (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) (⟨1483927,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8716_valid endpointValue8717_valid endpointPass8716_10
theorem atomReplay8716 : Numerics.SpanFeatureBounds (atomOwner ⟨8716,by decide⟩) (atomSpan ⟨8716,by decide⟩) (atomLeft ⟨8716,by decide⟩) (atomRight ⟨8716,by decide⟩) := by
  have hs : atomSpan ⟨8716,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8716,by decide⟩ = (⟨1125573187,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8716,by decide⟩ = (⟨1483927,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8716_0_0j0
  · exact n8716_0_0j1
  · exact n8716_0_0j2
  · exact n8716_0_0j3
  · exact n8716_0_0j4
  · exact n8716_0_0j5
  · exact n8716_0_0j6
  · exact n8716_0_0j7
  · exact n8716_0_0j8
  · exact n8716_0_0j9
  · exact n8716_0_0j10
private theorem n8717_0_0j0 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t0
private theorem n8717_0_0j1 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t1
private theorem n8717_0_0j2 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t2
private theorem n8717_0_0j3 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t3
private theorem n8717_0_0j5 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t5
private theorem n8717_0_0j6 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8717_0_0v (fun _ => activeSpan134) n8717_0_0t6
private theorem n8717_0_0j7 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t7
private theorem n8717_0_0j8 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t8
private theorem n8717_0_0j9 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8717_0_0v (by simp) n8717_0_0t9
private theorem n8717_0_0j4 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8717_valid endpointValue8718_valid endpointPass8717_4
private theorem n8717_0_0j10 : SpanFeatureComponent (atomOwner ⟨8717,by decide⟩) 134 (⟨1483927,2211840,by decide,by decide⟩ : ℚ) (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8717_valid endpointValue8718_valid endpointPass8717_10
theorem atomReplay8717 : Numerics.SpanFeatureBounds (atomOwner ⟨8717,by decide⟩) (atomSpan ⟨8717,by decide⟩) (atomLeft ⟨8717,by decide⟩) (atomRight ⟨8717,by decide⟩) := by
  have hs : atomSpan ⟨8717,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8717,by decide⟩ = (⟨1483927,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8717,by decide⟩ = (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8717_0_0j0
  · exact n8717_0_0j1
  · exact n8717_0_0j2
  · exact n8717_0_0j3
  · exact n8717_0_0j4
  · exact n8717_0_0j5
  · exact n8717_0_0j6
  · exact n8717_0_0j7
  · exact n8717_0_0j8
  · exact n8717_0_0j9
  · exact n8717_0_0j10
private theorem n8718_0_0j0 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t0
private theorem n8718_0_0j1 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t1
private theorem n8718_0_0j2 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t2
private theorem n8718_0_0j3 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t3
private theorem n8718_0_0j5 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t5
private theorem n8718_0_0j6 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8718_0_0v (fun _ => activeSpan134) n8718_0_0t6
private theorem n8718_0_0j7 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t7
private theorem n8718_0_0j8 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t8
private theorem n8718_0_0j9 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8718_0_0v (by simp) n8718_0_0t9
private theorem n8718_0_0j4 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8718_valid endpointValue8719_valid endpointPass8718_4
private theorem n8718_0_0j10 : SpanFeatureComponent (atomOwner ⟨8718,by decide⟩) 134 (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) (⟨140701509,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8718_valid endpointValue8719_valid endpointPass8718_10
theorem atomReplay8718 : Numerics.SpanFeatureBounds (atomOwner ⟨8718,by decide⟩) (atomSpan ⟨8718,by decide⟩) (atomLeft ⟨8718,by decide⟩) (atomRight ⟨8718,by decide⟩) := by
  have hs : atomSpan ⟨8718,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8718,by decide⟩ = (⟨30391174927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8718,by decide⟩ = (⟨140701509,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8718_0_0j0
  · exact n8718_0_0j1
  · exact n8718_0_0j2
  · exact n8718_0_0j3
  · exact n8718_0_0j4
  · exact n8718_0_0j5
  · exact n8718_0_0j6
  · exact n8718_0_0j7
  · exact n8718_0_0j8
  · exact n8718_0_0j9
  · exact n8718_0_0j10
private theorem n8719_0_0j0 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t0
private theorem n8719_0_0j1 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t1
private theorem n8719_0_0j2 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t2
private theorem n8719_0_0j3 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t3
private theorem n8719_0_0j5 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t5
private theorem n8719_0_0j6 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8719_0_0v (fun _ => activeSpan134) n8719_0_0t6
private theorem n8719_0_0j7 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t7
private theorem n8719_0_0j8 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t8
private theorem n8719_0_0j9 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8719_0_0v (by simp) n8719_0_0t9
private theorem n8719_0_0j4 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8719_valid endpointValue8720_valid endpointPass8719_4
private theorem n8719_0_0j10 : SpanFeatureComponent (atomOwner ⟨8719,by decide⟩) 134 (⟨140701509,209715200,by decide,by decide⟩ : ℚ) (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8719_valid endpointValue8720_valid endpointPass8719_10
theorem atomReplay8719 : Numerics.SpanFeatureBounds (atomOwner ⟨8719,by decide⟩) (atomSpan ⟨8719,by decide⟩) (atomLeft ⟨8719,by decide⟩) (atomRight ⟨8719,by decide⟩) := by
  have hs : atomSpan ⟨8719,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8719,by decide⟩ = (⟨140701509,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8719,by decide⟩ = (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8719_0_0j0
  · exact n8719_0_0j1
  · exact n8719_0_0j2
  · exact n8719_0_0j3
  · exact n8719_0_0j4
  · exact n8719_0_0j5
  · exact n8719_0_0j6
  · exact n8719_0_0j7
  · exact n8719_0_0j8
  · exact n8719_0_0j9
  · exact n8719_0_0j10
private theorem n8720_0_0j0 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t0
private theorem n8720_0_0j1 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t1
private theorem n8720_0_0j2 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t2
private theorem n8720_0_0j3 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t3
private theorem n8720_0_0j5 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t5
private theorem n8720_0_0j6 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8720_0_0v (fun _ => activeSpan134) n8720_0_0t6
private theorem n8720_0_0j7 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t7
private theorem n8720_0_0j8 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t8
private theorem n8720_0_0j9 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8720_0_0v (by simp) n8720_0_0t9
private theorem n8720_0_0j4 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8720_valid endpointValue8721_valid endpointPass8720_4
private theorem n8720_0_0j10 : SpanFeatureComponent (atomOwner ⟨8720,by decide⟩) 134 (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) (⟨474878611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8720_valid endpointValue8721_valid endpointPass8720_10
theorem atomReplay8720 : Numerics.SpanFeatureBounds (atomOwner ⟨8720,by decide⟩) (atomSpan ⟨8720,by decide⟩) (atomLeft ⟨8720,by decide⟩) (atomRight ⟨8720,by decide⟩) := by
  have hs : atomSpan ⟨8720,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8720,by decide⟩ = (⟨6078375601,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8720,by decide⟩ = (⟨474878611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8720_0_0j0
  · exact n8720_0_0j1
  · exact n8720_0_0j2
  · exact n8720_0_0j3
  · exact n8720_0_0j4
  · exact n8720_0_0j5
  · exact n8720_0_0j6
  · exact n8720_0_0j7
  · exact n8720_0_0j8
  · exact n8720_0_0j9
  · exact n8720_0_0j10
private theorem n8721_0_0j0 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t0
private theorem n8721_0_0j1 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t1
private theorem n8721_0_0j2 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t2
private theorem n8721_0_0j3 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t3
private theorem n8721_0_0j5 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t5
private theorem n8721_0_0j6 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8721_0_0v (fun _ => activeSpan134) n8721_0_0t6
private theorem n8721_0_0j7 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t7
private theorem n8721_0_0j8 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t8
private theorem n8721_0_0j9 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8721_0_0v (by simp) n8721_0_0t9
private theorem n8721_0_0j4 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8721_valid endpointValue8722_valid endpointPass8721_4
private theorem n8721_0_0j10 : SpanFeatureComponent (atomOwner ⟨8721,by decide⟩) 134 (⟨474878611,707788800,by decide,by decide⟩ : ℚ) (⟨225130261,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8721_valid endpointValue8722_valid endpointPass8721_10
theorem atomReplay8721 : Numerics.SpanFeatureBounds (atomOwner ⟨8721,by decide⟩) (atomSpan ⟨8721,by decide⟩) (atomLeft ⟨8721,by decide⟩) (atomRight ⟨8721,by decide⟩) := by
  have hs : atomSpan ⟨8721,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8721,by decide⟩ = (⟨474878611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8721,by decide⟩ = (⟨225130261,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8721_0_0j0
  · exact n8721_0_0j1
  · exact n8721_0_0j2
  · exact n8721_0_0j3
  · exact n8721_0_0j4
  · exact n8721_0_0j5
  · exact n8721_0_0j6
  · exact n8721_0_0j7
  · exact n8721_0_0j8
  · exact n8721_0_0j9
  · exact n8721_0_0j10
private theorem n8722_0_0j0 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t0
private theorem n8722_0_0j1 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t1
private theorem n8722_0_0j2 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t2
private theorem n8722_0_0j3 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t3
private theorem n8722_0_0j5 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t5
private theorem n8722_0_0j6 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8722_0_0v (fun _ => activeSpan134) n8722_0_0t6
private theorem n8722_0_0j7 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t7
private theorem n8722_0_0j8 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t8
private theorem n8722_0_0j9 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8722_0_0v (by simp) n8722_0_0t9
private theorem n8722_0_0j4 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8722_valid endpointValue8723_valid endpointPass8722_4
private theorem n8722_0_0j10 : SpanFeatureComponent (atomOwner ⟨8722,by decide⟩) 134 (⟨225130261,335544320,by decide,by decide⟩ : ℚ) (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8722_valid endpointValue8723_valid endpointPass8722_10
theorem atomReplay8722 : Numerics.SpanFeatureBounds (atomOwner ⟨8722,by decide⟩) (atomSpan ⟨8722,by decide⟩) (atomLeft ⟨8722,by decide⟩) (atomRight ⟨8722,by decide⟩) := by
  have hs : atomSpan ⟨8722,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8722,by decide⟩ = (⟨225130261,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8722,by decide⟩ = (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8722_0_0j0
  · exact n8722_0_0j1
  · exact n8722_0_0j2
  · exact n8722_0_0j3
  · exact n8722_0_0j4
  · exact n8722_0_0j5
  · exact n8722_0_0j6
  · exact n8722_0_0j7
  · exact n8722_0_0j8
  · exact n8722_0_0j9
  · exact n8722_0_0j10
private theorem n8723_0_0j0 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t0
private theorem n8723_0_0j1 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t1
private theorem n8723_0_0j2 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t2
private theorem n8723_0_0j3 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t3
private theorem n8723_0_0j5 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t5
private theorem n8723_0_0j6 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8723_0_0v (fun _ => activeSpan134) n8723_0_0t6
private theorem n8723_0_0j7 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t7
private theorem n8723_0_0j8 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t8
private theorem n8723_0_0j9 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8723_0_0v (by simp) n8723_0_0t9
private theorem n8723_0_0j4 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8723_valid endpointValue8724_valid endpointPass8723_4
private theorem n8723_0_0j10 : SpanFeatureComponent (atomOwner ⟨8723,by decide⟩) 134 (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8723_valid endpointValue8724_valid endpointPass8723_10
theorem atomReplay8723 : Numerics.SpanFeatureBounds (atomOwner ⟨8723,by decide⟩) (atomSpan ⟨8723,by decide⟩) (atomLeft ⟨8723,by decide⟩) (atomRight ⟨8723,by decide⟩) := by
  have hs : atomSpan ⟨8723,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8723,by decide⟩ = (⟨3799117549,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8723,by decide⟩ = (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8723_0_0j0
  · exact n8723_0_0j1
  · exact n8723_0_0j2
  · exact n8723_0_0j3
  · exact n8723_0_0j4
  · exact n8723_0_0j5
  · exact n8723_0_0j6
  · exact n8723_0_0j7
  · exact n8723_0_0j8
  · exact n8723_0_0j9
  · exact n8723_0_0j10
private theorem n8724_0_0j0 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t0
private theorem n8724_0_0j1 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t1
private theorem n8724_0_0j2 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t2
private theorem n8724_0_0j3 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t3
private theorem n8724_0_0j5 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t5
private theorem n8724_0_0j6 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8724_0_0v (fun _ => activeSpan134) n8724_0_0t6
private theorem n8724_0_0j7 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t7
private theorem n8724_0_0j8 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t8
private theorem n8724_0_0j9 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8724_0_0v (by simp) n8724_0_0t9
private theorem n8724_0_0j4 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8724_valid endpointValue8725_valid endpointPass8724_4
private theorem n8724_0_0j10 : SpanFeatureComponent (atomOwner ⟨8724,by decide⟩) 134 (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) (⟨439723,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8724_valid endpointValue8725_valid endpointPass8724_10
theorem atomReplay8724 : Numerics.SpanFeatureBounds (atomOwner ⟨8724,by decide⟩) (atomSpan ⟨8724,by decide⟩) (atomLeft ⟨8724,by decide⟩) (atomRight ⟨8724,by decide⟩) := by
  have hs : atomSpan ⟨8724,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8724,by decide⟩ = (⟨30393296569,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8724,by decide⟩ = (⟨439723,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8724_0_0j0
  · exact n8724_0_0j1
  · exact n8724_0_0j2
  · exact n8724_0_0j3
  · exact n8724_0_0j4
  · exact n8724_0_0j5
  · exact n8724_0_0j6
  · exact n8724_0_0j7
  · exact n8724_0_0j8
  · exact n8724_0_0j9
  · exact n8724_0_0j10
private theorem n8725_0_0j0 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t0
private theorem n8725_0_0j1 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t1
private theorem n8725_0_0j2 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t2
private theorem n8725_0_0j3 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t3
private theorem n8725_0_0j5 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t5
private theorem n8725_0_0j6 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8725_0_0v (fun _ => activeSpan134) n8725_0_0t6
private theorem n8725_0_0j7 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t7
private theorem n8725_0_0j8 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t8
private theorem n8725_0_0j9 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8725_0_0v (by simp) n8725_0_0t9
private theorem n8725_0_0j4 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8725_valid endpointValue8726_valid endpointPass8725_4
private theorem n8725_0_0j10 : SpanFeatureComponent (atomOwner ⟨8725,by decide⟩) 134 (⟨439723,655360,by decide,by decide⟩ : ℚ) (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8725_valid endpointValue8726_valid endpointPass8725_10
theorem atomReplay8725 : Numerics.SpanFeatureBounds (atomOwner ⟨8725,by decide⟩) (atomSpan ⟨8725,by decide⟩) (atomLeft ⟨8725,by decide⟩) (atomRight ⟨8725,by decide⟩) := by
  have hs : atomSpan ⟨8725,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8725,by decide⟩ = (⟨439723,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8725,by decide⟩ = (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8725_0_0j0
  · exact n8725_0_0j1
  · exact n8725_0_0j2
  · exact n8725_0_0j3
  · exact n8725_0_0j4
  · exact n8725_0_0j5
  · exact n8725_0_0j6
  · exact n8725_0_0j7
  · exact n8725_0_0j8
  · exact n8725_0_0j9
  · exact n8725_0_0j10
private theorem n8726_0_0j0 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t0
private theorem n8726_0_0j1 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t1
private theorem n8726_0_0j2 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t2
private theorem n8726_0_0j3 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t3
private theorem n8726_0_0j5 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t5
private theorem n8726_0_0j6 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8726_0_0v (fun _ => activeSpan134) n8726_0_0t6
private theorem n8726_0_0j7 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t7
private theorem n8726_0_0j8 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t8
private theorem n8726_0_0j9 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8726_0_0v (by simp) n8726_0_0t9
private theorem n8726_0_0j4 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8726_valid endpointValue8727_valid endpointPass8726_4
private theorem n8726_0_0j10 : SpanFeatureComponent (atomOwner ⟨8726,by decide⟩) 134 (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8726_valid endpointValue8727_valid endpointPass8726_10
theorem atomReplay8726 : Numerics.SpanFeatureBounds (atomOwner ⟨8726,by decide⟩) (atomSpan ⟨8726,by decide⟩) (atomLeft ⟨8726,by decide⟩) (atomRight ⟨8726,by decide⟩) := by
  have hs : atomSpan ⟨8726,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8726,by decide⟩ = (⟨30394011959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8726,by decide⟩ = (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8726_0_0j0
  · exact n8726_0_0j1
  · exact n8726_0_0j2
  · exact n8726_0_0j3
  · exact n8726_0_0j4
  · exact n8726_0_0j5
  · exact n8726_0_0j6
  · exact n8726_0_0j7
  · exact n8726_0_0j8
  · exact n8726_0_0j9
  · exact n8726_0_0j10
private theorem n8727_0_0j0 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t0
private theorem n8727_0_0j1 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t1
private theorem n8727_0_0j2 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t2
private theorem n8727_0_0j3 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t3
private theorem n8727_0_0j5 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t5
private theorem n8727_0_0j6 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8727_0_0v (fun _ => activeSpan134) n8727_0_0t6
private theorem n8727_0_0j7 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t7
private theorem n8727_0_0j8 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t8
private theorem n8727_0_0j9 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8727_0_0v (by simp) n8727_0_0t9
private theorem n8727_0_0j4 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8727_valid endpointValue8728_valid endpointPass8727_4
private theorem n8727_0_0j10 : SpanFeatureComponent (atomOwner ⟨8727,by decide⟩) 134 (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8727_valid endpointValue8728_valid endpointPass8727_10
theorem atomReplay8727 : Numerics.SpanFeatureBounds (atomOwner ⟨8727,by decide⟩) (atomSpan ⟨8727,by decide⟩) (atomLeft ⟨8727,by decide⟩) (atomRight ⟨8727,by decide⟩) := by
  have hs : atomSpan ⟨8727,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8727,by decide⟩ = (⟨759859279,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8727,by decide⟩ = (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8727_0_0j0
  · exact n8727_0_0j1
  · exact n8727_0_0j2
  · exact n8727_0_0j3
  · exact n8727_0_0j4
  · exact n8727_0_0j5
  · exact n8727_0_0j6
  · exact n8727_0_0j7
  · exact n8727_0_0j8
  · exact n8727_0_0j9
  · exact n8727_0_0j10
private theorem n8728_0_0j0 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t0
private theorem n8728_0_0j1 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t1
private theorem n8728_0_0j2 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t2
private theorem n8728_0_0j3 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t3
private theorem n8728_0_0j5 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t5
private theorem n8728_0_0j6 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8728_0_0v (fun _ => activeSpan134) n8728_0_0t6
private theorem n8728_0_0j7 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t7
private theorem n8728_0_0j8 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t8
private theorem n8728_0_0j9 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8728_0_0v (by simp) n8728_0_0t9
private theorem n8728_0_0j4 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8728_valid endpointValue8729_valid endpointPass8728_4
private theorem n8728_0_0j10 : SpanFeatureComponent (atomOwner ⟨8728,by decide⟩) 134 (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) (⟨474923321,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8728_valid endpointValue8729_valid endpointPass8728_10
theorem atomReplay8728 : Numerics.SpanFeatureBounds (atomOwner ⟨8728,by decide⟩) (atomSpan ⟨8728,by decide⟩) (atomLeft ⟨8728,by decide⟩) (atomRight ⟨8728,by decide⟩) := by
  have hs : atomSpan ⟨8728,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8728,by decide⟩ = (⟨1125730791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8728,by decide⟩ = (⟨474923321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8728_0_0j0
  · exact n8728_0_0j1
  · exact n8728_0_0j2
  · exact n8728_0_0j3
  · exact n8728_0_0j4
  · exact n8728_0_0j5
  · exact n8728_0_0j6
  · exact n8728_0_0j7
  · exact n8728_0_0j8
  · exact n8728_0_0j9
  · exact n8728_0_0j10
private theorem n8729_0_0j0 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t0
private theorem n8729_0_0j1 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t1
private theorem n8729_0_0j2 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t2
private theorem n8729_0_0j3 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t3
private theorem n8729_0_0j5 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t5
private theorem n8729_0_0j6 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8729_0_0v (fun _ => activeSpan134) n8729_0_0t6
private theorem n8729_0_0j7 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t7
private theorem n8729_0_0j8 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t8
private theorem n8729_0_0j9 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8729_0_0v (by simp) n8729_0_0t9
private theorem n8729_0_0j4 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8729_valid endpointValue8730_valid endpointPass8729_4
private theorem n8729_0_0j10 : SpanFeatureComponent (atomOwner ⟨8729,by decide⟩) 134 (⟨474923321,707788800,by decide,by decide⟩ : ℚ) (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8729_valid endpointValue8730_valid endpointPass8729_10
theorem atomReplay8729 : Numerics.SpanFeatureBounds (atomOwner ⟨8729,by decide⟩) (atomSpan ⟨8729,by decide⟩) (atomLeft ⟨8729,by decide⟩) (atomRight ⟨8729,by decide⟩) := by
  have hs : atomSpan ⟨8729,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8729,by decide⟩ = (⟨474923321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8729,by decide⟩ = (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8729_0_0j0
  · exact n8729_0_0j1
  · exact n8729_0_0j2
  · exact n8729_0_0j3
  · exact n8729_0_0j4
  · exact n8729_0_0j5
  · exact n8729_0_0j6
  · exact n8729_0_0j7
  · exact n8729_0_0j8
  · exact n8729_0_0j9
  · exact n8729_0_0j10
private theorem n8730_0_0j0 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t0
private theorem n8730_0_0j1 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t1
private theorem n8730_0_0j2 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t2
private theorem n8730_0_0j3 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t3
private theorem n8730_0_0j5 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t5
private theorem n8730_0_0j6 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8730_0_0v (fun _ => activeSpan134) n8730_0_0t6
private theorem n8730_0_0j7 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t7
private theorem n8730_0_0j8 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t8
private theorem n8730_0_0j9 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8730_0_0v (by simp) n8730_0_0t9
private theorem n8730_0_0j4 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8730_valid endpointValue8731_valid endpointPass8730_4
private theorem n8730_0_0j10 : SpanFeatureComponent (atomOwner ⟨8730,by decide⟩) 134 (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) (⟨140721379,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8730_valid endpointValue8731_valid endpointPass8730_10
theorem atomReplay8730 : Numerics.SpanFeatureBounds (atomOwner ⟨8730,by decide⟩) (atomSpan ⟨8730,by decide⟩) (atomLeft ⟨8730,by decide⟩) (atomRight ⟨8730,by decide⟩) := by
  have hs : atomSpan ⟨8730,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8730,by decide⟩ = (⟨6079090943,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8730,by decide⟩ = (⟨140721379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8730_0_0j0
  · exact n8730_0_0j1
  · exact n8730_0_0j2
  · exact n8730_0_0j3
  · exact n8730_0_0j4
  · exact n8730_0_0j5
  · exact n8730_0_0j6
  · exact n8730_0_0j7
  · exact n8730_0_0j8
  · exact n8730_0_0j9
  · exact n8730_0_0j10
private theorem n8731_0_0j0 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t0
private theorem n8731_0_0j1 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t1
private theorem n8731_0_0j2 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t2
private theorem n8731_0_0j3 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t3
private theorem n8731_0_0j5 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t5
private theorem n8731_0_0j6 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8731_0_0v (fun _ => activeSpan134) n8731_0_0t6
private theorem n8731_0_0j7 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t7
private theorem n8731_0_0j8 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t8
private theorem n8731_0_0j9 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8731_0_0v (by simp) n8731_0_0t9
private theorem n8731_0_0j4 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8731_valid endpointValue8732_valid endpointPass8731_4
private theorem n8731_0_0j10 : SpanFeatureComponent (atomOwner ⟨8731,by decide⟩) 134 (⟨140721379,209715200,by decide,by decide⟩ : ℚ) (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8731_valid endpointValue8732_valid endpointPass8731_10
theorem atomReplay8731 : Numerics.SpanFeatureBounds (atomOwner ⟨8731,by decide⟩) (atomSpan ⟨8731,by decide⟩) (atomLeft ⟨8731,by decide⟩) (atomRight ⟨8731,by decide⟩) := by
  have hs : atomSpan ⟨8731,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8731,by decide⟩ = (⟨140721379,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8731,by decide⟩ = (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8731_0_0j0
  · exact n8731_0_0j1
  · exact n8731_0_0j2
  · exact n8731_0_0j3
  · exact n8731_0_0j4
  · exact n8731_0_0j5
  · exact n8731_0_0j6
  · exact n8731_0_0j7
  · exact n8731_0_0j8
  · exact n8731_0_0j9
  · exact n8731_0_0j10
private theorem n8732_0_0j0 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t0
private theorem n8732_0_0j1 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t1
private theorem n8732_0_0j2 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t2
private theorem n8732_0_0j3 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t3
private theorem n8732_0_0j5 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t5
private theorem n8732_0_0j6 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8732_0_0v (fun _ => activeSpan134) n8732_0_0t6
private theorem n8732_0_0j7 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t7
private theorem n8732_0_0j8 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t8
private theorem n8732_0_0j9 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8732_0_0v (by simp) n8732_0_0t9
private theorem n8732_0_0j4 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8732_valid endpointValue8733_valid endpointPass8732_4
private theorem n8732_0_0j10 : SpanFeatureComponent (atomOwner ⟨8732,by decide⟩) 134 (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) (⟨927629,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8732_valid endpointValue8733_valid endpointPass8732_10
theorem atomReplay8732 : Numerics.SpanFeatureBounds (atomOwner ⟨8732,by decide⟩) (atomSpan ⟨8732,by decide⟩) (atomLeft ⟨8732,by decide⟩) (atomRight ⟨8732,by decide⟩) := by
  have hs : atomSpan ⟨8732,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8732,by decide⟩ = (⟨6079236397,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8732,by decide⟩ = (⟨927629,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8732_0_0j0
  · exact n8732_0_0j1
  · exact n8732_0_0j2
  · exact n8732_0_0j3
  · exact n8732_0_0j4
  · exact n8732_0_0j5
  · exact n8732_0_0j6
  · exact n8732_0_0j7
  · exact n8732_0_0j8
  · exact n8732_0_0j9
  · exact n8732_0_0j10
private theorem n8733_0_0j0 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t0
private theorem n8733_0_0j1 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t1
private theorem n8733_0_0j2 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t2
private theorem n8733_0_0j3 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t3
private theorem n8733_0_0j5 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t5
private theorem n8733_0_0j6 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8733_0_0v (fun _ => activeSpan134) n8733_0_0t6
private theorem n8733_0_0j7 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t7
private theorem n8733_0_0j8 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t8
private theorem n8733_0_0j9 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8733_0_0v (by simp) n8733_0_0t9
private theorem n8733_0_0j4 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8733_valid endpointValue8734_valid endpointPass8733_4
private theorem n8733_0_0j10 : SpanFeatureComponent (atomOwner ⟨8733,by decide⟩) 134 (⟨927629,1382400,by decide,by decide⟩ : ℚ) (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8733_valid endpointValue8734_valid endpointPass8733_10
theorem atomReplay8733 : Numerics.SpanFeatureBounds (atomOwner ⟨8733,by decide⟩) (atomSpan ⟨8733,by decide⟩) (atomLeft ⟨8733,by decide⟩) (atomRight ⟨8733,by decide⟩) := by
  have hs : atomSpan ⟨8733,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8733,by decide⟩ = (⟨927629,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8733,by decide⟩ = (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8733_0_0j0
  · exact n8733_0_0j1
  · exact n8733_0_0j2
  · exact n8733_0_0j3
  · exact n8733_0_0j4
  · exact n8733_0_0j5
  · exact n8733_0_0j6
  · exact n8733_0_0j7
  · exact n8733_0_0j8
  · exact n8733_0_0j9
  · exact n8733_0_0j10
private theorem n8734_0_0j0 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t0
private theorem n8734_0_0j1 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t1
private theorem n8734_0_0j2 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t2
private theorem n8734_0_0j3 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t3
private theorem n8734_0_0j5 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t5
private theorem n8734_0_0j6 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8734_0_0v (fun _ => activeSpan134) n8734_0_0t6
private theorem n8734_0_0j7 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t7
private theorem n8734_0_0j8 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t8
private theorem n8734_0_0j9 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8734_0_0v (by simp) n8734_0_0t9
private theorem n8734_0_0j4 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8734_valid endpointValue8735_valid endpointPass8734_4
private theorem n8734_0_0j10 : SpanFeatureComponent (atomOwner ⟨8734,by decide⟩) 134 (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8734_valid endpointValue8735_valid endpointPass8734_10
theorem atomReplay8734 : Numerics.SpanFeatureBounds (atomOwner ⟨8734,by decide⟩) (atomSpan ⟨8734,by decide⟩) (atomLeft ⟨8734,by decide⟩) (atomRight ⟨8734,by decide⟩) := by
  have hs : atomSpan ⟨8734,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8734,by decide⟩ = (⟨1125811597,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8734,by decide⟩ = (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8734_0_0j0
  · exact n8734_0_0j1
  · exact n8734_0_0j2
  · exact n8734_0_0j3
  · exact n8734_0_0j4
  · exact n8734_0_0j5
  · exact n8734_0_0j6
  · exact n8734_0_0j7
  · exact n8734_0_0j8
  · exact n8734_0_0j9
  · exact n8734_0_0j10
private theorem n8735_0_0j0 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t0
private theorem n8735_0_0j1 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t1
private theorem n8735_0_0j2 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t2
private theorem n8735_0_0j3 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t3
private theorem n8735_0_0j5 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t5
private theorem n8735_0_0j6 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8735_0_0v (fun _ => activeSpan134) n8735_0_0t6
private theorem n8735_0_0j7 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t7
private theorem n8735_0_0j8 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t8
private theorem n8735_0_0j9 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8735_0_0v (by simp) n8735_0_0t9
private theorem n8735_0_0j4 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8735_valid endpointValue8736_valid endpointPass8735_4
private theorem n8735_0_0j10 : SpanFeatureComponent (atomOwner ⟨8735,by decide⟩) 134 (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8735_valid endpointValue8736_valid endpointPass8735_10
theorem atomReplay8735 : Numerics.SpanFeatureBounds (atomOwner ⟨8735,by decide⟩) (atomSpan ⟨8735,by decide⟩) (atomLeft ⟨8735,by decide⟩) (atomRight ⟨8735,by decide⟩) := by
  have hs : atomSpan ⟨8735,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8735,by decide⟩ = (⟨759932003,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8735,by decide⟩ = (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8735_0_0j0
  · exact n8735_0_0j1
  · exact n8735_0_0j2
  · exact n8735_0_0j3
  · exact n8735_0_0j4
  · exact n8735_0_0j5
  · exact n8735_0_0j6
  · exact n8735_0_0j7
  · exact n8735_0_0j8
  · exact n8735_0_0j9
  · exact n8735_0_0j10

theorem replayPart272 : CoversIndices AtomReplayed 8704 8736 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8704 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8704
  · intro h
    exact atomReplay8705
  · intro h
    exact atomReplay8706
  · intro h
    exact atomReplay8707
  · intro h
    exact atomReplay8708
  · intro h
    exact atomReplay8709
  · intro h
    exact atomReplay8710
  · intro h
    exact atomReplay8711
  · intro h
    exact atomReplay8712
  · intro h
    exact atomReplay8713
  · intro h
    exact atomReplay8714
  · intro h
    exact atomReplay8715
  · intro h
    exact atomReplay8716
  · intro h
    exact atomReplay8717
  · intro h
    exact atomReplay8718
  · intro h
    exact atomReplay8719
  · intro h
    exact atomReplay8720
  · intro h
    exact atomReplay8721
  · intro h
    exact atomReplay8722
  · intro h
    exact atomReplay8723
  · intro h
    exact atomReplay8724
  · intro h
    exact atomReplay8725
  · intro h
    exact atomReplay8726
  · intro h
    exact atomReplay8727
  · intro h
    exact atomReplay8728
  · intro h
    exact atomReplay8729
  · intro h
    exact atomReplay8730
  · intro h
    exact atomReplay8731
  · intro h
    exact atomReplay8732
  · intro h
    exact atomReplay8733
  · intro h
    exact atomReplay8734
  · intro h
    exact atomReplay8735
end Frankl.CertificateFeature
