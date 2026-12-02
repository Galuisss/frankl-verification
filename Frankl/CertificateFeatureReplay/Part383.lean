import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part383
import Frankl.CertificateFeatureReplay.Part381
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12256_0_0j0 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t0
private theorem n12256_0_0j1 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t1
private theorem n12256_0_0j2 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t2
private theorem n12256_0_0j3 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t3
private theorem n12256_0_0j5 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t5
private theorem n12256_0_0j6 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12256_0_0v (fun _ => activeSpan141) n12256_0_0t6
private theorem n12256_0_0j7 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t7
private theorem n12256_0_0j8 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t8
private theorem n12256_0_0j9 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12256_0_0v (by simp) n12256_0_0t9
private theorem n12256_0_0j4 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12256_valid endpointValue12257_valid endpointPass12256_4
private theorem n12256_0_0j10 : SpanFeatureComponent (atomOwner ⟨12256,by decide⟩) 141 (⟨18483427,26214400,by decide,by decide⟩ : ℚ) (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12256_valid endpointValue12257_valid endpointPass12256_10
theorem atomReplay12256 : Numerics.SpanFeatureBounds (atomOwner ⟨12256,by decide⟩) (atomSpan ⟨12256,by decide⟩) (atomLeft ⟨12256,by decide⟩) (atomRight ⟨12256,by decide⟩) := by
  have hs : atomSpan ⟨12256,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12256,by decide⟩ = (⟨18483427,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12256,by decide⟩ = (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12256_0_0j0
  · exact n12256_0_0j1
  · exact n12256_0_0j2
  · exact n12256_0_0j3
  · exact n12256_0_0j4
  · exact n12256_0_0j5
  · exact n12256_0_0j6
  · exact n12256_0_0j7
  · exact n12256_0_0j8
  · exact n12256_0_0j9
  · exact n12256_0_0j10
private theorem n12257_0_0j0 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t0
private theorem n12257_0_0j1 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t1
private theorem n12257_0_0j2 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t2
private theorem n12257_0_0j3 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t3
private theorem n12257_0_0j5 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t5
private theorem n12257_0_0j6 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12257_0_0v (fun _ => activeSpan141) n12257_0_0t6
private theorem n12257_0_0j7 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t7
private theorem n12257_0_0j8 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t8
private theorem n12257_0_0j9 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12257_0_0v (by simp) n12257_0_0t9
private theorem n12257_0_0j4 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12257_valid endpointValue12258_valid endpointPass12257_4
private theorem n12257_0_0j10 : SpanFeatureComponent (atomOwner ⟨12257,by decide⟩) 141 (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) (⟨121841,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12257_valid endpointValue12258_valid endpointPass12257_10
theorem atomReplay12257 : Numerics.SpanFeatureBounds (atomOwner ⟨12257,by decide⟩) (atomSpan ⟨12257,by decide⟩) (atomLeft ⟨12257,by decide⟩) (atomRight ⟨12257,by decide⟩) := by
  have hs : atomSpan ⟨12257,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12257,by decide⟩ = (⟨3992452577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12257,by decide⟩ = (⟨121841,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12257_0_0j0
  · exact n12257_0_0j1
  · exact n12257_0_0j2
  · exact n12257_0_0j3
  · exact n12257_0_0j4
  · exact n12257_0_0j5
  · exact n12257_0_0j6
  · exact n12257_0_0j7
  · exact n12257_0_0j8
  · exact n12257_0_0j9
  · exact n12257_0_0j10
private theorem n12258_0_0j0 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t0
private theorem n12258_0_0j1 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t1
private theorem n12258_0_0j2 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t2
private theorem n12258_0_0j3 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t3
private theorem n12258_0_0j5 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t5
private theorem n12258_0_0j6 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12258_0_0v (fun _ => activeSpan141) n12258_0_0t6
private theorem n12258_0_0j7 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t7
private theorem n12258_0_0j8 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t8
private theorem n12258_0_0j9 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12258_0_0v (by simp) n12258_0_0t9
private theorem n12258_0_0j4 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12258_valid endpointValue12259_valid endpointPass12258_4
private theorem n12258_0_0j10 : SpanFeatureComponent (atomOwner ⟨12258,by decide⟩) 141 (⟨121841,172800,by decide,by decide⟩ : ℚ) (⟨147871117,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12258_valid endpointValue12259_valid endpointPass12258_10
theorem atomReplay12258 : Numerics.SpanFeatureBounds (atomOwner ⟨12258,by decide⟩) (atomSpan ⟨12258,by decide⟩) (atomLeft ⟨12258,by decide⟩) (atomRight ⟨12258,by decide⟩) := by
  have hs : atomSpan ⟨12258,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12258,by decide⟩ = (⟨121841,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12258,by decide⟩ = (⟨147871117,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12258_0_0j0
  · exact n12258_0_0j1
  · exact n12258_0_0j2
  · exact n12258_0_0j3
  · exact n12258_0_0j4
  · exact n12258_0_0j5
  · exact n12258_0_0j6
  · exact n12258_0_0j7
  · exact n12258_0_0j8
  · exact n12258_0_0j9
  · exact n12258_0_0j10
private theorem n12259_0_0j0 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t0
private theorem n12259_0_0j1 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t1
private theorem n12259_0_0j2 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t2
private theorem n12259_0_0j3 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t3
private theorem n12259_0_0j5 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t5
private theorem n12259_0_0j6 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12259_0_0v (fun _ => activeSpan141) n12259_0_0t6
private theorem n12259_0_0j7 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t7
private theorem n12259_0_0j8 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t8
private theorem n12259_0_0j9 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12259_0_0v (by simp) n12259_0_0t9
private theorem n12259_0_0j4 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12259_valid endpointValue12260_valid endpointPass12259_4
private theorem n12259_0_0j10 : SpanFeatureComponent (atomOwner ⟨12259,by decide⟩) 141 (⟨147871117,209715200,by decide,by decide⟩ : ℚ) (⟨499069423,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12259_valid endpointValue12260_valid endpointPass12259_10
theorem atomReplay12259 : Numerics.SpanFeatureBounds (atomOwner ⟨12259,by decide⟩) (atomSpan ⟨12259,by decide⟩) (atomLeft ⟨12259,by decide⟩) (atomRight ⟨12259,by decide⟩) := by
  have hs : atomSpan ⟨12259,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12259,by decide⟩ = (⟨147871117,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12259,by decide⟩ = (⟨499069423,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12259_0_0j0
  · exact n12259_0_0j1
  · exact n12259_0_0j2
  · exact n12259_0_0j3
  · exact n12259_0_0j4
  · exact n12259_0_0j5
  · exact n12259_0_0j6
  · exact n12259_0_0j7
  · exact n12259_0_0j8
  · exact n12259_0_0j9
  · exact n12259_0_0j10
private theorem n12260_0_0j0 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t0
private theorem n12260_0_0j1 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t1
private theorem n12260_0_0j2 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t2
private theorem n12260_0_0j3 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t3
private theorem n12260_0_0j5 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t5
private theorem n12260_0_0j6 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12260_0_0v (fun _ => activeSpan141) n12260_0_0t6
private theorem n12260_0_0j7 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t7
private theorem n12260_0_0j8 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t8
private theorem n12260_0_0j9 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12260_0_0v (by simp) n12260_0_0t9
private theorem n12260_0_0j4 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12260_valid endpointValue12261_valid endpointPass12260_4
private theorem n12260_0_0j10 : SpanFeatureComponent (atomOwner ⟨12260,by decide⟩) 141 (⟨499069423,707788800,by decide,by decide⟩ : ℚ) (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12260_valid endpointValue12261_valid endpointPass12260_10
theorem atomReplay12260 : Numerics.SpanFeatureBounds (atomOwner ⟨12260,by decide⟩) (atomSpan ⟨12260,by decide⟩) (atomLeft ⟨12260,by decide⟩) (atomRight ⟨12260,by decide⟩) := by
  have hs : atomSpan ⟨12260,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12260,by decide⟩ = (⟨499069423,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12260,by decide⟩ = (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12260_0_0j0
  · exact n12260_0_0j1
  · exact n12260_0_0j2
  · exact n12260_0_0j3
  · exact n12260_0_0j4
  · exact n12260_0_0j5
  · exact n12260_0_0j6
  · exact n12260_0_0j7
  · exact n12260_0_0j8
  · exact n12260_0_0j9
  · exact n12260_0_0j10
private theorem n12261_0_0j0 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t0
private theorem n12261_0_0j1 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t1
private theorem n12261_0_0j2 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t2
private theorem n12261_0_0j3 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t3
private theorem n12261_0_0j5 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t5
private theorem n12261_0_0j6 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12261_0_0v (fun _ => activeSpan141) n12261_0_0t6
private theorem n12261_0_0j7 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t7
private theorem n12261_0_0j8 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t8
private theorem n12261_0_0j9 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12261_0_0v (by simp) n12261_0_0t9
private theorem n12261_0_0j4 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12261_valid endpointValue12262_valid endpointPass12261_4
private theorem n12261_0_0j10 : SpanFeatureComponent (atomOwner ⟨12261,by decide⟩) 141 (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) (⟨2310549,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12261_valid endpointValue12262_valid endpointPass12261_10
theorem atomReplay12261 : Numerics.SpanFeatureBounds (atomOwner ⟨12261,by decide⟩) (atomSpan ⟨12261,by decide⟩) (atomLeft ⟨12261,by decide⟩) (atomRight ⟨12261,by decide⟩) := by
  have hs : atomSpan ⟨12261,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12261,by decide⟩ = (⟨3992591557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12261,by decide⟩ = (⟨2310549,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12261_0_0j0
  · exact n12261_0_0j1
  · exact n12261_0_0j2
  · exact n12261_0_0j3
  · exact n12261_0_0j4
  · exact n12261_0_0j5
  · exact n12261_0_0j6
  · exact n12261_0_0j7
  · exact n12261_0_0j8
  · exact n12261_0_0j9
  · exact n12261_0_0j10
private theorem n12262_0_0j0 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t0
private theorem n12262_0_0j1 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t1
private theorem n12262_0_0j2 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t2
private theorem n12262_0_0j3 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t3
private theorem n12262_0_0j5 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t5
private theorem n12262_0_0j6 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12262_0_0v (fun _ => activeSpan141) n12262_0_0t6
private theorem n12262_0_0j7 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t7
private theorem n12262_0_0j8 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t8
private theorem n12262_0_0j9 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12262_0_0v (by simp) n12262_0_0t9
private theorem n12262_0_0j4 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12262_valid endpointValue12263_valid endpointPass12262_4
private theorem n12262_0_0j10 : SpanFeatureComponent (atomOwner ⟨12262,by decide⟩) 141 (⟨2310549,3276800,by decide,by decide⟩ : ℚ) (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12262_valid endpointValue12263_valid endpointPass12262_10
theorem atomReplay12262 : Numerics.SpanFeatureBounds (atomOwner ⟨12262,by decide⟩) (atomSpan ⟨12262,by decide⟩) (atomLeft ⟨12262,by decide⟩) (atomRight ⟨12262,by decide⟩) := by
  have hs : atomSpan ⟨12262,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12262,by decide⟩ = (⟨2310549,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12262,by decide⟩ = (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12262_0_0j0
  · exact n12262_0_0j1
  · exact n12262_0_0j2
  · exact n12262_0_0j3
  · exact n12262_0_0j4
  · exact n12262_0_0j5
  · exact n12262_0_0j6
  · exact n12262_0_0j7
  · exact n12262_0_0j8
  · exact n12262_0_0j9
  · exact n12262_0_0j10
private theorem n12263_0_0j0 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t0
private theorem n12263_0_0j1 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t1
private theorem n12263_0_0j2 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t2
private theorem n12263_0_0j3 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t3
private theorem n12263_0_0j5 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t5
private theorem n12263_0_0j6 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12263_0_0v (fun _ => activeSpan141) n12263_0_0t6
private theorem n12263_0_0j7 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t7
private theorem n12263_0_0j8 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t8
private theorem n12263_0_0j9 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12263_0_0v (by simp) n12263_0_0t9
private theorem n12263_0_0j4 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12263_valid endpointValue12264_valid endpointPass12263_4
private theorem n12263_0_0j10 : SpanFeatureComponent (atomOwner ⟨12263,by decide⟩) 141 (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) (⟨499088213,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12263_valid endpointValue12264_valid endpointPass12263_10
theorem atomReplay12263 : Numerics.SpanFeatureBounds (atomOwner ⟨12263,by decide⟩) (atomSpan ⟨12263,by decide⟩) (atomLeft ⟨12263,by decide⟩) (atomRight ⟨12263,by decide⟩) := by
  have hs : atomSpan ⟨12263,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12263,by decide⟩ = (⟨3992666723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12263,by decide⟩ = (⟨499088213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12263_0_0j0
  · exact n12263_0_0j1
  · exact n12263_0_0j2
  · exact n12263_0_0j3
  · exact n12263_0_0j4
  · exact n12263_0_0j5
  · exact n12263_0_0j6
  · exact n12263_0_0j7
  · exact n12263_0_0j8
  · exact n12263_0_0j9
  · exact n12263_0_0j10
private theorem n12264_0_0j0 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t0
private theorem n12264_0_0j1 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t1
private theorem n12264_0_0j2 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t2
private theorem n12264_0_0j3 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t3
private theorem n12264_0_0j5 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t5
private theorem n12264_0_0j6 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12264_0_0v (fun _ => activeSpan141) n12264_0_0t6
private theorem n12264_0_0j7 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t7
private theorem n12264_0_0j8 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t8
private theorem n12264_0_0j9 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12264_0_0v (by simp) n12264_0_0t9
private theorem n12264_0_0j4 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12264_valid endpointValue12265_valid endpointPass12264_4
private theorem n12264_0_0j10 : SpanFeatureComponent (atomOwner ⟨12264,by decide⟩) 141 (⟨499088213,707788800,by decide,by decide⟩ : ℚ) (⟨147879467,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12264_valid endpointValue12265_valid endpointPass12264_10
theorem atomReplay12264 : Numerics.SpanFeatureBounds (atomOwner ⟨12264,by decide⟩) (atomSpan ⟨12264,by decide⟩) (atomLeft ⟨12264,by decide⟩) (atomRight ⟨12264,by decide⟩) := by
  have hs : atomSpan ⟨12264,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12264,by decide⟩ = (⟨499088213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12264,by decide⟩ = (⟨147879467,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12264_0_0j0
  · exact n12264_0_0j1
  · exact n12264_0_0j2
  · exact n12264_0_0j3
  · exact n12264_0_0j4
  · exact n12264_0_0j5
  · exact n12264_0_0j6
  · exact n12264_0_0j7
  · exact n12264_0_0j8
  · exact n12264_0_0j9
  · exact n12264_0_0j10
private theorem n12265_0_0j0 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t0
private theorem n12265_0_0j1 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t1
private theorem n12265_0_0j2 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t2
private theorem n12265_0_0j3 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t3
private theorem n12265_0_0j5 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t5
private theorem n12265_0_0j6 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12265_0_0v (fun _ => activeSpan141) n12265_0_0t6
private theorem n12265_0_0j7 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t7
private theorem n12265_0_0j8 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t8
private theorem n12265_0_0j9 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12265_0_0v (by simp) n12265_0_0t9
private theorem n12265_0_0j4 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12265_valid endpointValue12266_valid endpointPass12265_4
private theorem n12265_0_0j10 : SpanFeatureComponent (atomOwner ⟨12265,by decide⟩) 141 (⟨147879467,209715200,by decide,by decide⟩ : ℚ) (⟨7798411,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12265_valid endpointValue12266_valid endpointPass12265_10
theorem atomReplay12265 : Numerics.SpanFeatureBounds (atomOwner ⟨12265,by decide⟩) (atomSpan ⟨12265,by decide⟩) (atomLeft ⟨12265,by decide⟩) (atomRight ⟨12265,by decide⟩) := by
  have hs : atomSpan ⟨12265,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12265,by decide⟩ = (⟨147879467,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12265,by decide⟩ = (⟨7798411,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12265_0_0j0
  · exact n12265_0_0j1
  · exact n12265_0_0j2
  · exact n12265_0_0j3
  · exact n12265_0_0j4
  · exact n12265_0_0j5
  · exact n12265_0_0j6
  · exact n12265_0_0j7
  · exact n12265_0_0j8
  · exact n12265_0_0j9
  · exact n12265_0_0j10
private theorem n12266_0_0j0 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t0
private theorem n12266_0_0j1 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t1
private theorem n12266_0_0j2 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t2
private theorem n12266_0_0j3 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t3
private theorem n12266_0_0j5 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t5
private theorem n12266_0_0j6 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12266_0_0v (fun _ => activeSpan141) n12266_0_0t6
private theorem n12266_0_0j7 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t7
private theorem n12266_0_0j8 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t8
private theorem n12266_0_0j9 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12266_0_0v (by simp) n12266_0_0t9
private theorem n12266_0_0j4 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12266_valid endpointValue12267_valid endpointPass12266_4
private theorem n12266_0_0j10 : SpanFeatureComponent (atomOwner ⟨12266,by decide⟩) 141 (⟨7798411,11059200,by decide,by decide⟩ : ℚ) (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12266_valid endpointValue12267_valid endpointPass12266_10
theorem atomReplay12266 : Numerics.SpanFeatureBounds (atomOwner ⟨12266,by decide⟩) (atomSpan ⟨12266,by decide⟩) (atomLeft ⟨12266,by decide⟩) (atomRight ⟨12266,by decide⟩) := by
  have hs : atomSpan ⟨12266,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12266,by decide⟩ = (⟨7798411,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12266,by decide⟩ = (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12266_0_0j0
  · exact n12266_0_0j1
  · exact n12266_0_0j2
  · exact n12266_0_0j3
  · exact n12266_0_0j4
  · exact n12266_0_0j5
  · exact n12266_0_0j6
  · exact n12266_0_0j7
  · exact n12266_0_0j8
  · exact n12266_0_0j9
  · exact n12266_0_0j10
private theorem n12267_0_0j0 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t0
private theorem n12267_0_0j1 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t1
private theorem n12267_0_0j2 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t2
private theorem n12267_0_0j3 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t3
private theorem n12267_0_0j5 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t5
private theorem n12267_0_0j6 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12267_0_0v (fun _ => activeSpan141) n12267_0_0t6
private theorem n12267_0_0j7 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t7
private theorem n12267_0_0j8 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t8
private theorem n12267_0_0j9 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12267_0_0v (by simp) n12267_0_0t9
private theorem n12267_0_0j4 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12267_valid endpointValue12268_valid endpointPass12267_4
private theorem n12267_0_0j10 : SpanFeatureComponent (atomOwner ⟨12267,by decide⟩) 141 (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) (⟨18485513,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12267_valid endpointValue12268_valid endpointPass12267_10
theorem atomReplay12267 : Numerics.SpanFeatureBounds (atomOwner ⟨12267,by decide⟩) (atomSpan ⟨12267,by decide⟩) (atomLeft ⟨12267,by decide⟩) (atomRight ⟨12267,by decide⟩) := by
  have hs : atomSpan ⟨12267,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12267,by decide⟩ = (⟨3992828167,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12267,by decide⟩ = (⟨18485513,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12267_0_0j0
  · exact n12267_0_0j1
  · exact n12267_0_0j2
  · exact n12267_0_0j3
  · exact n12267_0_0j4
  · exact n12267_0_0j5
  · exact n12267_0_0j6
  · exact n12267_0_0j7
  · exact n12267_0_0j8
  · exact n12267_0_0j9
  · exact n12267_0_0j10
private theorem n12268_0_0j0 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t0
private theorem n12268_0_0j1 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t1
private theorem n12268_0_0j2 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t2
private theorem n12268_0_0j3 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t3
private theorem n12268_0_0j5 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t5
private theorem n12268_0_0j6 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12268_0_0v (fun _ => activeSpan141) n12268_0_0t6
private theorem n12268_0_0j7 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t7
private theorem n12268_0_0j8 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t8
private theorem n12268_0_0j9 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12268_0_0v (by simp) n12268_0_0t9
private theorem n12268_0_0j4 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12268_valid endpointValue12269_valid endpointPass12268_4
private theorem n12268_0_0j10 : SpanFeatureComponent (atomOwner ⟨12268,by decide⟩) 141 (⟨18485513,26214400,by decide,by decide⟩ : ℚ) (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12268_valid endpointValue12269_valid endpointPass12268_10
theorem atomReplay12268 : Numerics.SpanFeatureBounds (atomOwner ⟨12268,by decide⟩) (atomSpan ⟨12268,by decide⟩) (atomLeft ⟨12268,by decide⟩) (atomRight ⟨12268,by decide⟩) := by
  have hs : atomSpan ⟨12268,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12268,by decide⟩ = (⟨18485513,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12268,by decide⟩ = (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12268_0_0j0
  · exact n12268_0_0j1
  · exact n12268_0_0j2
  · exact n12268_0_0j3
  · exact n12268_0_0j4
  · exact n12268_0_0j5
  · exact n12268_0_0j6
  · exact n12268_0_0j7
  · exact n12268_0_0j8
  · exact n12268_0_0j9
  · exact n12268_0_0j10
private theorem n12269_0_0j0 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t0
private theorem n12269_0_0j1 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t1
private theorem n12269_0_0j2 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t2
private theorem n12269_0_0j3 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t3
private theorem n12269_0_0j5 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t5
private theorem n12269_0_0j6 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12269_0_0v (fun _ => activeSpan141) n12269_0_0t6
private theorem n12269_0_0j7 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t7
private theorem n12269_0_0j8 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t8
private theorem n12269_0_0j9 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12269_0_0v (by simp) n12269_0_0t9
private theorem n12269_0_0j4 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12269_valid endpointValue12270_valid endpointPass12269_4
private theorem n12269_0_0j10 : SpanFeatureComponent (atomOwner ⟨12269,by decide⟩) 141 (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) (⟨62389981,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12269_valid endpointValue12270_valid endpointPass12269_10
theorem atomReplay12269 : Numerics.SpanFeatureBounds (atomOwner ⟨12269,by decide⟩) (atomSpan ⟨12269,by decide⟩) (atomLeft ⟨12269,by decide⟩) (atomRight ⟨12269,by decide⟩) := by
  have hs : atomSpan ⟨12269,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12269,by decide⟩ = (⟨3992914349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12269,by decide⟩ = (⟨62389981,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12269_0_0j0
  · exact n12269_0_0j1
  · exact n12269_0_0j2
  · exact n12269_0_0j3
  · exact n12269_0_0j4
  · exact n12269_0_0j5
  · exact n12269_0_0j6
  · exact n12269_0_0j7
  · exact n12269_0_0j8
  · exact n12269_0_0j9
  · exact n12269_0_0j10
private theorem n12270_0_0j0 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t0
private theorem n12270_0_0j1 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t1
private theorem n12270_0_0j2 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t2
private theorem n12270_0_0j3 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t3
private theorem n12270_0_0j5 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t5
private theorem n12270_0_0j6 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12270_0_0v (fun _ => activeSpan141) n12270_0_0t6
private theorem n12270_0_0j7 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t7
private theorem n12270_0_0j8 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t8
private theorem n12270_0_0j9 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12270_0_0v (by simp) n12270_0_0t9
private theorem n12270_0_0j4 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12270_valid endpointValue12271_valid endpointPass12270_4
private theorem n12270_0_0j10 : SpanFeatureComponent (atomOwner ⟨12270,by decide⟩) 141 (⟨62389981,88473600,by decide,by decide⟩ : ℚ) (⟨147889041,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12270_valid endpointValue12271_valid endpointPass12270_10
theorem atomReplay12270 : Numerics.SpanFeatureBounds (atomOwner ⟨12270,by decide⟩) (atomSpan ⟨12270,by decide⟩) (atomLeft ⟨12270,by decide⟩) (atomRight ⟨12270,by decide⟩) := by
  have hs : atomSpan ⟨12270,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12270,by decide⟩ = (⟨62389981,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12270,by decide⟩ = (⟨147889041,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12270_0_0j0
  · exact n12270_0_0j1
  · exact n12270_0_0j2
  · exact n12270_0_0j3
  · exact n12270_0_0j4
  · exact n12270_0_0j5
  · exact n12270_0_0j6
  · exact n12270_0_0j7
  · exact n12270_0_0j8
  · exact n12270_0_0j9
  · exact n12270_0_0j10
private theorem n12271_0_0j0 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t0
private theorem n12271_0_0j1 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t1
private theorem n12271_0_0j2 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t2
private theorem n12271_0_0j3 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t3
private theorem n12271_0_0j5 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t5
private theorem n12271_0_0j6 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12271_0_0v (fun _ => activeSpan141) n12271_0_0t6
private theorem n12271_0_0j7 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t7
private theorem n12271_0_0j8 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t8
private theorem n12271_0_0j9 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12271_0_0v (by simp) n12271_0_0t9
private theorem n12271_0_0j4 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12271_valid endpointValue12272_valid endpointPass12271_4
private theorem n12271_0_0j10 : SpanFeatureComponent (atomOwner ⟨12271,by decide⟩) 141 (⟨147889041,209715200,by decide,by decide⟩ : ℚ) (⟨499131289,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12271_valid endpointValue12272_valid endpointPass12271_10
theorem atomReplay12271 : Numerics.SpanFeatureBounds (atomOwner ⟨12271,by decide⟩) (atomSpan ⟨12271,by decide⟩) (atomLeft ⟨12271,by decide⟩) (atomRight ⟨12271,by decide⟩) := by
  have hs : atomSpan ⟨12271,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12271,by decide⟩ = (⟨147889041,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12271,by decide⟩ = (⟨499131289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12271_0_0j0
  · exact n12271_0_0j1
  · exact n12271_0_0j2
  · exact n12271_0_0j3
  · exact n12271_0_0j4
  · exact n12271_0_0j5
  · exact n12271_0_0j6
  · exact n12271_0_0j7
  · exact n12271_0_0j8
  · exact n12271_0_0j9
  · exact n12271_0_0j10
private theorem n12272_0_0j0 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t0
private theorem n12272_0_0j1 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t1
private theorem n12272_0_0j2 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t2
private theorem n12272_0_0j3 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t3
private theorem n12272_0_0j5 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t5
private theorem n12272_0_0j6 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12272_0_0v (fun _ => activeSpan141) n12272_0_0t6
private theorem n12272_0_0j7 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t7
private theorem n12272_0_0j8 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t8
private theorem n12272_0_0j9 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12272_0_0v (by simp) n12272_0_0t9
private theorem n12272_0_0j4 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12272_valid endpointValue12273_valid endpointPass12272_4
private theorem n12272_0_0j10 : SpanFeatureComponent (atomOwner ⟨12272,by decide⟩) 141 (⟨499131289,707788800,by decide,by decide⟩ : ℚ) (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12272_valid endpointValue12273_valid endpointPass12272_10
theorem atomReplay12272 : Numerics.SpanFeatureBounds (atomOwner ⟨12272,by decide⟩) (atomSpan ⟨12272,by decide⟩) (atomLeft ⟨12272,by decide⟩) (atomRight ⟨12272,by decide⟩) := by
  have hs : atomSpan ⟨12272,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12272,by decide⟩ = (⟨499131289,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12272,by decide⟩ = (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12272_0_0j0
  · exact n12272_0_0j1
  · exact n12272_0_0j2
  · exact n12272_0_0j3
  · exact n12272_0_0j4
  · exact n12272_0_0j5
  · exact n12272_0_0j6
  · exact n12272_0_0j7
  · exact n12272_0_0j8
  · exact n12272_0_0j9
  · exact n12272_0_0j10
private theorem n12273_0_0j0 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t0
private theorem n12273_0_0j1 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t1
private theorem n12273_0_0j2 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t2
private theorem n12273_0_0j3 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t3
private theorem n12273_0_0j5 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t5
private theorem n12273_0_0j6 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12273_0_0v (fun _ => activeSpan141) n12273_0_0t6
private theorem n12273_0_0j7 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t7
private theorem n12273_0_0j8 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t8
private theorem n12273_0_0j9 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12273_0_0v (by simp) n12273_0_0t9
private theorem n12273_0_0j4 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12273_valid endpointValue12274_valid endpointPass12273_4
private theorem n12273_0_0j10 : SpanFeatureComponent (atomOwner ⟨12273,by decide⟩) 141 (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) (⟨36107,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12273_valid endpointValue12274_valid endpointPass12273_10
theorem atomReplay12273 : Numerics.SpanFeatureBounds (atomOwner ⟨12273,by decide⟩) (atomSpan ⟨12273,by decide⟩) (atomLeft ⟨12273,by decide⟩) (atomRight ⟨12273,by decide⟩) := by
  have hs : atomSpan ⟨12273,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12273,by decide⟩ = (⟨3993097393,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12273,by decide⟩ = (⟨36107,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12273_0_0j0
  · exact n12273_0_0j1
  · exact n12273_0_0j2
  · exact n12273_0_0j3
  · exact n12273_0_0j4
  · exact n12273_0_0j5
  · exact n12273_0_0j6
  · exact n12273_0_0j7
  · exact n12273_0_0j8
  · exact n12273_0_0j9
  · exact n12273_0_0j10
private theorem n12274_0_0j0 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t0
private theorem n12274_0_0j1 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t1
private theorem n12274_0_0j2 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t2
private theorem n12274_0_0j3 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t3
private theorem n12274_0_0j5 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t5
private theorem n12274_0_0j6 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12274_0_0v (fun _ => activeSpan141) n12274_0_0t6
private theorem n12274_0_0j7 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t7
private theorem n12274_0_0j8 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t8
private theorem n12274_0_0j9 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12274_0_0v (by simp) n12274_0_0t9
private theorem n12274_0_0j4 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12274_valid endpointValue12275_valid endpointPass12274_4
private theorem n12274_0_0j10 : SpanFeatureComponent (atomOwner ⟨12274,by decide⟩) 141 (⟨36107,51200,by decide,by decide⟩ : ℚ) (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12274_valid endpointValue12275_valid endpointPass12274_10
theorem atomReplay12274 : Numerics.SpanFeatureBounds (atomOwner ⟨12274,by decide⟩) (atomSpan ⟨12274,by decide⟩) (atomLeft ⟨12274,by decide⟩) (atomRight ⟨12274,by decide⟩) := by
  have hs : atomSpan ⟨12274,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12274,by decide⟩ = (⟨36107,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12274,by decide⟩ = (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12274_0_0j0
  · exact n12274_0_0j1
  · exact n12274_0_0j2
  · exact n12274_0_0j3
  · exact n12274_0_0j4
  · exact n12274_0_0j5
  · exact n12274_0_0j6
  · exact n12274_0_0j7
  · exact n12274_0_0j8
  · exact n12274_0_0j9
  · exact n12274_0_0j10
private theorem n12275_0_0j0 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t0
private theorem n12275_0_0j1 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t1
private theorem n12275_0_0j2 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t2
private theorem n12275_0_0j3 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t3
private theorem n12275_0_0j5 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t5
private theorem n12275_0_0j6 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12275_0_0v (fun _ => activeSpan141) n12275_0_0t6
private theorem n12275_0_0j7 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t7
private theorem n12275_0_0j8 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t8
private theorem n12275_0_0j9 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12275_0_0v (by simp) n12275_0_0t9
private theorem n12275_0_0j4 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12275_valid endpointValue12276_valid endpointPass12275_4
private theorem n12275_0_0j10 : SpanFeatureComponent (atomOwner ⟨12275,by decide⟩) 141 (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) (⟨499155479,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12275_valid endpointValue12276_valid endpointPass12275_10
theorem atomReplay12275 : Numerics.SpanFeatureBounds (atomOwner ⟨12275,by decide⟩) (atomSpan ⟨12275,by decide⟩) (atomLeft ⟨12275,by decide⟩) (atomRight ⟨12275,by decide⟩) := by
  have hs : atomSpan ⟨12275,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12275,by decide⟩ = (⟨3993194159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12275,by decide⟩ = (⟨499155479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12275_0_0j0
  · exact n12275_0_0j1
  · exact n12275_0_0j2
  · exact n12275_0_0j3
  · exact n12275_0_0j4
  · exact n12275_0_0j5
  · exact n12275_0_0j6
  · exact n12275_0_0j7
  · exact n12275_0_0j8
  · exact n12275_0_0j9
  · exact n12275_0_0j10
private theorem n12276_0_0j0 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t0
private theorem n12276_0_0j1 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t1
private theorem n12276_0_0j2 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t2
private theorem n12276_0_0j3 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t3
private theorem n12276_0_0j5 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t5
private theorem n12276_0_0j6 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12276_0_0v (fun _ => activeSpan141) n12276_0_0t6
private theorem n12276_0_0j7 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t7
private theorem n12276_0_0j8 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t8
private theorem n12276_0_0j9 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12276_0_0v (by simp) n12276_0_0t9
private theorem n12276_0_0j4 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12276_valid endpointValue12277_valid endpointPass12276_4
private theorem n12276_0_0j10 : SpanFeatureComponent (atomOwner ⟨12276,by decide⟩) 141 (⟨499155479,707788800,by decide,by decide⟩ : ℚ) (⟨147899791,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12276_valid endpointValue12277_valid endpointPass12276_10
theorem atomReplay12276 : Numerics.SpanFeatureBounds (atomOwner ⟨12276,by decide⟩) (atomSpan ⟨12276,by decide⟩) (atomLeft ⟨12276,by decide⟩) (atomRight ⟨12276,by decide⟩) := by
  have hs : atomSpan ⟨12276,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12276,by decide⟩ = (⟨499155479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12276,by decide⟩ = (⟨147899791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12276_0_0j0
  · exact n12276_0_0j1
  · exact n12276_0_0j2
  · exact n12276_0_0j3
  · exact n12276_0_0j4
  · exact n12276_0_0j5
  · exact n12276_0_0j6
  · exact n12276_0_0j7
  · exact n12276_0_0j8
  · exact n12276_0_0j9
  · exact n12276_0_0j10
private theorem n12277_0_0j0 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t0
private theorem n12277_0_0j1 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t1
private theorem n12277_0_0j2 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t2
private theorem n12277_0_0j3 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t3
private theorem n12277_0_0j5 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t5
private theorem n12277_0_0j6 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12277_0_0v (fun _ => activeSpan141) n12277_0_0t6
private theorem n12277_0_0j7 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t7
private theorem n12277_0_0j8 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t8
private theorem n12277_0_0j9 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12277_0_0v (by simp) n12277_0_0t9
private theorem n12277_0_0j4 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12277_valid endpointValue12278_valid endpointPass12277_4
private theorem n12277_0_0j10 : SpanFeatureComponent (atomOwner ⟨12277,by decide⟩) 141 (⟨147899791,209715200,by decide,by decide⟩ : ℚ) (⟨62396027,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12277_valid endpointValue12278_valid endpointPass12277_10
theorem atomReplay12277 : Numerics.SpanFeatureBounds (atomOwner ⟨12277,by decide⟩) (atomSpan ⟨12277,by decide⟩) (atomLeft ⟨12277,by decide⟩) (atomRight ⟨12277,by decide⟩) := by
  have hs : atomSpan ⟨12277,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12277,by decide⟩ = (⟨147899791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12277,by decide⟩ = (⟨62396027,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12277_0_0j0
  · exact n12277_0_0j1
  · exact n12277_0_0j2
  · exact n12277_0_0j3
  · exact n12277_0_0j4
  · exact n12277_0_0j5
  · exact n12277_0_0j6
  · exact n12277_0_0j7
  · exact n12277_0_0j8
  · exact n12277_0_0j9
  · exact n12277_0_0j10
private theorem n12278_0_0j0 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t0
private theorem n12278_0_0j1 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t1
private theorem n12278_0_0j2 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t2
private theorem n12278_0_0j3 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t3
private theorem n12278_0_0j5 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t5
private theorem n12278_0_0j6 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12278_0_0v (fun _ => activeSpan141) n12278_0_0t6
private theorem n12278_0_0j7 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t7
private theorem n12278_0_0j8 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t8
private theorem n12278_0_0j9 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12278_0_0v (by simp) n12278_0_0t9
private theorem n12278_0_0j4 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12278_valid endpointValue12279_valid endpointPass12278_4
private theorem n12278_0_0j10 : SpanFeatureComponent (atomOwner ⟨12278,by decide⟩) 141 (⟨62396027,88473600,by decide,by decide⟩ : ℚ) (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12278_valid endpointValue12279_valid endpointPass12278_10
theorem atomReplay12278 : Numerics.SpanFeatureBounds (atomOwner ⟨12278,by decide⟩) (atomSpan ⟨12278,by decide⟩) (atomLeft ⟨12278,by decide⟩) (atomRight ⟨12278,by decide⟩) := by
  have hs : atomSpan ⟨12278,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12278,by decide⟩ = (⟨62396027,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12278,by decide⟩ = (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12278_0_0j0
  · exact n12278_0_0j1
  · exact n12278_0_0j2
  · exact n12278_0_0j3
  · exact n12278_0_0j4
  · exact n12278_0_0j5
  · exact n12278_0_0j6
  · exact n12278_0_0j7
  · exact n12278_0_0j8
  · exact n12278_0_0j9
  · exact n12278_0_0j10
private theorem n12279_0_0j0 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t0
private theorem n12279_0_0j1 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t1
private theorem n12279_0_0j2 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t2
private theorem n12279_0_0j3 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t3
private theorem n12279_0_0j5 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t5
private theorem n12279_0_0j6 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12279_0_0v (fun _ => activeSpan141) n12279_0_0t6
private theorem n12279_0_0j7 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t7
private theorem n12279_0_0j8 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t8
private theorem n12279_0_0j9 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12279_0_0v (by simp) n12279_0_0t9
private theorem n12279_0_0j4 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12279_valid endpointValue12280_valid endpointPass12279_4
private theorem n12279_0_0j10 : SpanFeatureComponent (atomOwner ⟨12279,by decide⟩) 141 (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) (⟨18488199,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12279_valid endpointValue12280_valid endpointPass12279_10
theorem atomReplay12279 : Numerics.SpanFeatureBounds (atomOwner ⟨12279,by decide⟩) (atomSpan ⟨12279,by decide⟩) (atomLeft ⟨12279,by decide⟩) (atomRight ⟨12279,by decide⟩) := by
  have hs : atomSpan ⟨12279,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12279,by decide⟩ = (⟨3993397939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12279,by decide⟩ = (⟨18488199,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12279_0_0j0
  · exact n12279_0_0j1
  · exact n12279_0_0j2
  · exact n12279_0_0j3
  · exact n12279_0_0j4
  · exact n12279_0_0j5
  · exact n12279_0_0j6
  · exact n12279_0_0j7
  · exact n12279_0_0j8
  · exact n12279_0_0j9
  · exact n12279_0_0j10
private theorem n12280_0_0j0 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t0
private theorem n12280_0_0j1 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t1
private theorem n12280_0_0j2 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t2
private theorem n12280_0_0j3 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t3
private theorem n12280_0_0j5 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t5
private theorem n12280_0_0j6 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12280_0_0v (fun _ => activeSpan141) n12280_0_0t6
private theorem n12280_0_0j7 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t7
private theorem n12280_0_0j8 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t8
private theorem n12280_0_0j9 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12280_0_0v (by simp) n12280_0_0t9
private theorem n12280_0_0j4 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12280_valid endpointValue12281_valid endpointPass12280_4
private theorem n12280_0_0j10 : SpanFeatureComponent (atomOwner ⟨12280,by decide⟩) 141 (⟨18488199,26214400,by decide,by decide⟩ : ℚ) (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12280_valid endpointValue12281_valid endpointPass12280_10
theorem atomReplay12280 : Numerics.SpanFeatureBounds (atomOwner ⟨12280,by decide⟩) (atomSpan ⟨12280,by decide⟩) (atomLeft ⟨12280,by decide⟩) (atomRight ⟨12280,by decide⟩) := by
  have hs : atomSpan ⟨12280,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12280,by decide⟩ = (⟨18488199,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12280,by decide⟩ = (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12280_0_0j0
  · exact n12280_0_0j1
  · exact n12280_0_0j2
  · exact n12280_0_0j3
  · exact n12280_0_0j4
  · exact n12280_0_0j5
  · exact n12280_0_0j6
  · exact n12280_0_0j7
  · exact n12280_0_0j8
  · exact n12280_0_0j9
  · exact n12280_0_0j10
private theorem n12281_0_0j0 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t0
private theorem n12281_0_0j1 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t1
private theorem n12281_0_0j2 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t2
private theorem n12281_0_0j3 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t3
private theorem n12281_0_0j5 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t5
private theorem n12281_0_0j6 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12281_0_0v (fun _ => activeSpan141) n12281_0_0t6
private theorem n12281_0_0j7 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t7
private theorem n12281_0_0j8 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t8
private theorem n12281_0_0j9 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12281_0_0v (by simp) n12281_0_0t9
private theorem n12281_0_0j4 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12281_valid endpointValue12282_valid endpointPass12281_4
private theorem n12281_0_0j10 : SpanFeatureComponent (atomOwner ⟨12281,by decide⟩) 141 (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) (⟨7799921,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12281_valid endpointValue12282_valid endpointPass12281_10
theorem atomReplay12281 : Numerics.SpanFeatureBounds (atomOwner ⟨12281,by decide⟩) (atomSpan ⟨12281,by decide⟩) (atomLeft ⟨12281,by decide⟩) (atomRight ⟨12281,by decide⟩) := by
  have hs : atomSpan ⟨12281,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12281,by decide⟩ = (⟨3993504857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12281,by decide⟩ = (⟨7799921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12281_0_0j0
  · exact n12281_0_0j1
  · exact n12281_0_0j2
  · exact n12281_0_0j3
  · exact n12281_0_0j4
  · exact n12281_0_0j5
  · exact n12281_0_0j6
  · exact n12281_0_0j7
  · exact n12281_0_0j8
  · exact n12281_0_0j9
  · exact n12281_0_0j10
private theorem n12282_0_0j0 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t0
private theorem n12282_0_0j1 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t1
private theorem n12282_0_0j2 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t2
private theorem n12282_0_0j3 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t3
private theorem n12282_0_0j5 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t5
private theorem n12282_0_0j6 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12282_0_0v (fun _ => activeSpan141) n12282_0_0t6
private theorem n12282_0_0j7 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t7
private theorem n12282_0_0j8 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t8
private theorem n12282_0_0j9 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12282_0_0v (by simp) n12282_0_0t9
private theorem n12282_0_0j4 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12282_valid endpointValue12283_valid endpointPass12282_4
private theorem n12282_0_0j10 : SpanFeatureComponent (atomOwner ⟨12282,by decide⟩) 141 (⟨7799921,11059200,by decide,by decide⟩ : ℚ) (⟨147911669,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12282_valid endpointValue12283_valid endpointPass12282_10
theorem atomReplay12282 : Numerics.SpanFeatureBounds (atomOwner ⟨12282,by decide⟩) (atomSpan ⟨12282,by decide⟩) (atomLeft ⟨12282,by decide⟩) (atomRight ⟨12282,by decide⟩) := by
  have hs : atomSpan ⟨12282,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12282,by decide⟩ = (⟨7799921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12282,by decide⟩ = (⟨147911669,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12282_0_0j0
  · exact n12282_0_0j1
  · exact n12282_0_0j2
  · exact n12282_0_0j3
  · exact n12282_0_0j4
  · exact n12282_0_0j5
  · exact n12282_0_0j6
  · exact n12282_0_0j7
  · exact n12282_0_0j8
  · exact n12282_0_0j9
  · exact n12282_0_0j10
private theorem n12283_0_0j0 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t0
private theorem n12283_0_0j1 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t1
private theorem n12283_0_0j2 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t2
private theorem n12283_0_0j3 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t3
private theorem n12283_0_0j5 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t5
private theorem n12283_0_0j6 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12283_0_0v (fun _ => activeSpan141) n12283_0_0t6
private theorem n12283_0_0j7 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t7
private theorem n12283_0_0j8 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t8
private theorem n12283_0_0j9 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12283_0_0v (by simp) n12283_0_0t9
private theorem n12283_0_0j4 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12283_valid endpointValue12284_valid endpointPass12283_4
private theorem n12283_0_0j10 : SpanFeatureComponent (atomOwner ⟨12283,by decide⟩) 141 (⟨147911669,209715200,by decide,by decide⟩ : ℚ) (⟨499208923,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12283_valid endpointValue12284_valid endpointPass12283_10
theorem atomReplay12283 : Numerics.SpanFeatureBounds (atomOwner ⟨12283,by decide⟩) (atomSpan ⟨12283,by decide⟩) (atomLeft ⟨12283,by decide⟩) (atomRight ⟨12283,by decide⟩) := by
  have hs : atomSpan ⟨12283,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12283,by decide⟩ = (⟨147911669,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12283,by decide⟩ = (⟨499208923,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12283_0_0j0
  · exact n12283_0_0j1
  · exact n12283_0_0j2
  · exact n12283_0_0j3
  · exact n12283_0_0j4
  · exact n12283_0_0j5
  · exact n12283_0_0j6
  · exact n12283_0_0j7
  · exact n12283_0_0j8
  · exact n12283_0_0j9
  · exact n12283_0_0j10
private theorem n12284_0_0j0 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t0
private theorem n12284_0_0j1 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t1
private theorem n12284_0_0j2 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t2
private theorem n12284_0_0j3 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t3
private theorem n12284_0_0j5 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t5
private theorem n12284_0_0j6 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12284_0_0v (fun _ => activeSpan141) n12284_0_0t6
private theorem n12284_0_0j7 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t7
private theorem n12284_0_0j8 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t8
private theorem n12284_0_0j9 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12284_0_0v (by simp) n12284_0_0t9
private theorem n12284_0_0j4 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12284_valid endpointValue12285_valid endpointPass12284_4
private theorem n12284_0_0j10 : SpanFeatureComponent (atomOwner ⟨12284,by decide⟩) 141 (⟨499208923,707788800,by decide,by decide⟩ : ℚ) (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12284_valid endpointValue12285_valid endpointPass12284_10
theorem atomReplay12284 : Numerics.SpanFeatureBounds (atomOwner ⟨12284,by decide⟩) (atomSpan ⟨12284,by decide⟩) (atomLeft ⟨12284,by decide⟩) (atomRight ⟨12284,by decide⟩) := by
  have hs : atomSpan ⟨12284,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12284,by decide⟩ = (⟨499208923,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12284,by decide⟩ = (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12284_0_0j0
  · exact n12284_0_0j1
  · exact n12284_0_0j2
  · exact n12284_0_0j3
  · exact n12284_0_0j4
  · exact n12284_0_0j5
  · exact n12284_0_0j6
  · exact n12284_0_0j7
  · exact n12284_0_0j8
  · exact n12284_0_0j9
  · exact n12284_0_0j10
private theorem n12285_0_0j0 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t0
private theorem n12285_0_0j1 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t1
private theorem n12285_0_0j2 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t2
private theorem n12285_0_0j3 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t3
private theorem n12285_0_0j5 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t5
private theorem n12285_0_0j6 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12285_0_0v (fun _ => activeSpan141) n12285_0_0t6
private theorem n12285_0_0j7 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t7
private theorem n12285_0_0j8 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t8
private theorem n12285_0_0j9 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12285_0_0v (by simp) n12285_0_0t9
private theorem n12285_0_0j4 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12285_valid endpointValue12286_valid endpointPass12285_4
private theorem n12285_0_0j10 : SpanFeatureComponent (atomOwner ⟨12285,by decide⟩) 141 (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) (⟨2311219,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12285_valid endpointValue12286_valid endpointPass12285_10
theorem atomReplay12285 : Numerics.SpanFeatureBounds (atomOwner ⟨12285,by decide⟩) (atomSpan ⟨12285,by decide⟩) (atomLeft ⟨12285,by decide⟩) (atomRight ⟨12285,by decide⟩) := by
  have hs : atomSpan ⟨12285,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12285,by decide⟩ = (⟨3993728509,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12285,by decide⟩ = (⟨2311219,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12285_0_0j0
  · exact n12285_0_0j1
  · exact n12285_0_0j2
  · exact n12285_0_0j3
  · exact n12285_0_0j4
  · exact n12285_0_0j5
  · exact n12285_0_0j6
  · exact n12285_0_0j7
  · exact n12285_0_0j8
  · exact n12285_0_0j9
  · exact n12285_0_0j10
private theorem n12286_0_0j0 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t0
private theorem n12286_0_0j1 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t1
private theorem n12286_0_0j2 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t2
private theorem n12286_0_0j3 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t3
private theorem n12286_0_0j5 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t5
private theorem n12286_0_0j6 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12286_0_0v (fun _ => activeSpan141) n12286_0_0t6
private theorem n12286_0_0j7 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t7
private theorem n12286_0_0j8 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t8
private theorem n12286_0_0j9 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12286_0_0v (by simp) n12286_0_0t9
private theorem n12286_0_0j4 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12286_valid endpointValue12287_valid endpointPass12286_4
private theorem n12286_0_0j10 : SpanFeatureComponent (atomOwner ⟨12286,by decide⟩) 141 (⟨2311219,3276800,by decide,by decide⟩ : ℚ) (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12286_valid endpointValue12287_valid endpointPass12286_10
theorem atomReplay12286 : Numerics.SpanFeatureBounds (atomOwner ⟨12286,by decide⟩) (atomSpan ⟨12286,by decide⟩) (atomLeft ⟨12286,by decide⟩) (atomRight ⟨12286,by decide⟩) := by
  have hs : atomSpan ⟨12286,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12286,by decide⟩ = (⟨2311219,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12286,by decide⟩ = (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12286_0_0j0
  · exact n12286_0_0j1
  · exact n12286_0_0j2
  · exact n12286_0_0j3
  · exact n12286_0_0j4
  · exact n12286_0_0j5
  · exact n12286_0_0j6
  · exact n12286_0_0j7
  · exact n12286_0_0j8
  · exact n12286_0_0j9
  · exact n12286_0_0j10
private theorem n12287_0_0j0 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t0
private theorem n12287_0_0j1 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t1
private theorem n12287_0_0j2 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t2
private theorem n12287_0_0j3 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t3
private theorem n12287_0_0j5 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t5
private theorem n12287_0_0j6 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12287_0_0v (fun _ => activeSpan141) n12287_0_0t6
private theorem n12287_0_0j7 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t7
private theorem n12287_0_0j8 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t8
private theorem n12287_0_0j9 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12287_0_0v (by simp) n12287_0_0t9
private theorem n12287_0_0j4 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12287_valid endpointValue12288_valid endpointPass12287_4
private theorem n12287_0_0j10 : SpanFeatureComponent (atomOwner ⟨12287,by decide⟩) 141 (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) (⟨499238081,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12287_valid endpointValue12288_valid endpointPass12287_10
theorem atomReplay12287 : Numerics.SpanFeatureBounds (atomOwner ⟨12287,by decide⟩) (atomSpan ⟨12287,by decide⟩) (atomLeft ⟨12287,by decide⟩) (atomRight ⟨12287,by decide⟩) := by
  have hs : atomSpan ⟨12287,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12287,by decide⟩ = (⟨3993845147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12287,by decide⟩ = (⟨499238081,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12287_0_0j0
  · exact n12287_0_0j1
  · exact n12287_0_0j2
  · exact n12287_0_0j3
  · exact n12287_0_0j4
  · exact n12287_0_0j5
  · exact n12287_0_0j6
  · exact n12287_0_0j7
  · exact n12287_0_0j8
  · exact n12287_0_0j9
  · exact n12287_0_0j10

theorem replayPart383 : CoversIndices AtomReplayed 12256 12288 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12256 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12256
  · intro h
    exact atomReplay12257
  · intro h
    exact atomReplay12258
  · intro h
    exact atomReplay12259
  · intro h
    exact atomReplay12260
  · intro h
    exact atomReplay12261
  · intro h
    exact atomReplay12262
  · intro h
    exact atomReplay12263
  · intro h
    exact atomReplay12264
  · intro h
    exact atomReplay12265
  · intro h
    exact atomReplay12266
  · intro h
    exact atomReplay12267
  · intro h
    exact atomReplay12268
  · intro h
    exact atomReplay12269
  · intro h
    exact atomReplay12270
  · intro h
    exact atomReplay12271
  · intro h
    exact atomReplay12272
  · intro h
    exact atomReplay12273
  · intro h
    exact atomReplay12274
  · intro h
    exact atomReplay12275
  · intro h
    exact atomReplay12276
  · intro h
    exact atomReplay12277
  · intro h
    exact atomReplay12278
  · intro h
    exact atomReplay12279
  · intro h
    exact atomReplay12280
  · intro h
    exact atomReplay12281
  · intro h
    exact atomReplay12282
  · intro h
    exact atomReplay12283
  · intro h
    exact atomReplay12284
  · intro h
    exact atomReplay12285
  · intro h
    exact atomReplay12286
  · intro h
    exact atomReplay12287
end Frankl.CertificateFeature
