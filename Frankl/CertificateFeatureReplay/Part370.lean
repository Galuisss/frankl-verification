import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part370
import Frankl.CertificateFeatureReplay.Part368
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11840_0_0j0 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t0
private theorem n11840_0_0j1 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t1
private theorem n11840_0_0j2 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t2
private theorem n11840_0_0j3 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t3
private theorem n11840_0_0j5 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t5
private theorem n11840_0_0j6 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11840_0_0v (fun _ => activeSpan140) n11840_0_0t6
private theorem n11840_0_0j7 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t7
private theorem n11840_0_0j8 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t8
private theorem n11840_0_0j9 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11840_0_0v (by simp) n11840_0_0t9
private theorem n11840_0_0j4 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11840_valid endpointValue11841_valid endpointPass11840_4
private theorem n11840_0_0j10 : SpanFeatureComponent (atomOwner ⟨11840,by decide⟩) 140 (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) (⟨235313079,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11840_valid endpointValue11841_valid endpointPass11840_10
theorem atomReplay11840 : Numerics.SpanFeatureBounds (atomOwner ⟨11840,by decide⟩) (atomSpan ⟨11840,by decide⟩) (atomLeft ⟨11840,by decide⟩) (atomRight ⟨11840,by decide⟩) := by
  have hs : atomSpan ⟨11840,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11840,by decide⟩ = (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11840,by decide⟩ = (⟨235313079,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11840_0_0j0
  · exact n11840_0_0j1
  · exact n11840_0_0j2
  · exact n11840_0_0j3
  · exact n11840_0_0j4
  · exact n11840_0_0j5
  · exact n11840_0_0j6
  · exact n11840_0_0j7
  · exact n11840_0_0j8
  · exact n11840_0_0j9
  · exact n11840_0_0j10
private theorem n11841_0_0j0 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t0
private theorem n11841_0_0j1 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t1
private theorem n11841_0_0j2 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t2
private theorem n11841_0_0j3 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t3
private theorem n11841_0_0j5 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t5
private theorem n11841_0_0j6 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11841_0_0v (fun _ => activeSpan140) n11841_0_0t6
private theorem n11841_0_0j7 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t7
private theorem n11841_0_0j8 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t8
private theorem n11841_0_0j9 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11841_0_0v (by simp) n11841_0_0t9
private theorem n11841_0_0j4 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11841_valid endpointValue11842_valid endpointPass11841_4
private theorem n11841_0_0j10 : SpanFeatureComponent (atomOwner ⟨11841,by decide⟩) 140 (⟨235313079,335544320,by decide,by decide⟩ : ℚ) (⟨3787,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11841_valid endpointValue11842_valid endpointPass11841_10
theorem atomReplay11841 : Numerics.SpanFeatureBounds (atomOwner ⟨11841,by decide⟩) (atomSpan ⟨11841,by decide⟩) (atomLeft ⟨11841,by decide⟩) (atomRight ⟨11841,by decide⟩) := by
  have hs : atomSpan ⟨11841,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11841,by decide⟩ = (⟨235313079,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11841,by decide⟩ = (⟨3787,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11841_0_0j0
  · exact n11841_0_0j1
  · exact n11841_0_0j2
  · exact n11841_0_0j3
  · exact n11841_0_0j4
  · exact n11841_0_0j5
  · exact n11841_0_0j6
  · exact n11841_0_0j7
  · exact n11841_0_0j8
  · exact n11841_0_0j9
  · exact n11841_0_0j10
private theorem n11842_0_0j0 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t0
private theorem n11842_0_0j1 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t1
private theorem n11842_0_0j2 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t2
private theorem n11842_0_0j3 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t3
private theorem n11842_0_0j5 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t5
private theorem n11842_0_0j6 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11842_0_0v (fun _ => activeSpan140) n11842_0_0t6
private theorem n11842_0_0j7 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t7
private theorem n11842_0_0j8 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t8
private theorem n11842_0_0j9 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11842_0_0v (by simp) n11842_0_0t9
private theorem n11842_0_0j4 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11842_valid endpointValue11843_valid endpointPass11842_4
private theorem n11842_0_0j10 : SpanFeatureComponent (atomOwner ⟨11842,by decide⟩) 140 (⟨3787,5400,by decide,by decide⟩ : ℚ) (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11842_valid endpointValue11843_valid endpointPass11842_10
theorem atomReplay11842 : Numerics.SpanFeatureBounds (atomOwner ⟨11842,by decide⟩) (atomSpan ⟨11842,by decide⟩) (atomLeft ⟨11842,by decide⟩) (atomRight ⟨11842,by decide⟩) := by
  have hs : atomSpan ⟨11842,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11842,by decide⟩ = (⟨3787,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11842,by decide⟩ = (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11842_0_0j0
  · exact n11842_0_0j1
  · exact n11842_0_0j2
  · exact n11842_0_0j3
  · exact n11842_0_0j4
  · exact n11842_0_0j5
  · exact n11842_0_0j6
  · exact n11842_0_0j7
  · exact n11842_0_0j8
  · exact n11842_0_0j9
  · exact n11842_0_0j10
private theorem n11843_0_0j0 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t0
private theorem n11843_0_0j1 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t1
private theorem n11843_0_0j2 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t2
private theorem n11843_0_0j3 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t3
private theorem n11843_0_0j5 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t5
private theorem n11843_0_0j6 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11843_0_0v (fun _ => activeSpan140) n11843_0_0t6
private theorem n11843_0_0j7 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t7
private theorem n11843_0_0j8 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t8
private theorem n11843_0_0j9 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11843_0_0v (by simp) n11843_0_0t9
private theorem n11843_0_0j4 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11843_valid endpointValue11844_valid endpointPass11843_4
private theorem n11843_0_0j10 : SpanFeatureComponent (atomOwner ⟨11843,by decide⟩) 140 (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) (⟨147076141,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11843_valid endpointValue11844_valid endpointPass11843_10
theorem atomReplay11843 : Numerics.SpanFeatureBounds (atomOwner ⟨11843,by decide⟩) (atomSpan ⟨11843,by decide⟩) (atomLeft ⟨11843,by decide⟩) (atomRight ⟨11843,by decide⟩) := by
  have hs : atomSpan ⟨11843,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11843,by decide⟩ = (⟨6353610419,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11843,by decide⟩ = (⟨147076141,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11843_0_0j0
  · exact n11843_0_0j1
  · exact n11843_0_0j2
  · exact n11843_0_0j3
  · exact n11843_0_0j4
  · exact n11843_0_0j5
  · exact n11843_0_0j6
  · exact n11843_0_0j7
  · exact n11843_0_0j8
  · exact n11843_0_0j9
  · exact n11843_0_0j10
private theorem n11844_0_0j0 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t0
private theorem n11844_0_0j1 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t1
private theorem n11844_0_0j2 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t2
private theorem n11844_0_0j3 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t3
private theorem n11844_0_0j5 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t5
private theorem n11844_0_0j6 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11844_0_0v (fun _ => activeSpan140) n11844_0_0t6
private theorem n11844_0_0j7 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t7
private theorem n11844_0_0j8 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t8
private theorem n11844_0_0j9 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11844_0_0v (by simp) n11844_0_0t9
private theorem n11844_0_0j4 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11844_valid endpointValue11845_valid endpointPass11844_4
private theorem n11844_0_0j10 : SpanFeatureComponent (atomOwner ⟨11844,by decide⟩) 140 (⟨147076141,209715200,by decide,by decide⟩ : ℚ) (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11844_valid endpointValue11845_valid endpointPass11844_10
theorem atomReplay11844 : Numerics.SpanFeatureBounds (atomOwner ⟨11844,by decide⟩) (atomSpan ⟨11844,by decide⟩) (atomLeft ⟨11844,by decide⟩) (atomRight ⟨11844,by decide⟩) := by
  have hs : atomSpan ⟨11844,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11844,by decide⟩ = (⟨147076141,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11844,by decide⟩ = (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11844_0_0j0
  · exact n11844_0_0j1
  · exact n11844_0_0j2
  · exact n11844_0_0j3
  · exact n11844_0_0j4
  · exact n11844_0_0j5
  · exact n11844_0_0j6
  · exact n11844_0_0j7
  · exact n11844_0_0j8
  · exact n11844_0_0j9
  · exact n11844_0_0j10
private theorem n11845_0_0j0 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t0
private theorem n11845_0_0j1 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t1
private theorem n11845_0_0j2 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t2
private theorem n11845_0_0j3 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t3
private theorem n11845_0_0j5 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t5
private theorem n11845_0_0j6 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11845_0_0v (fun _ => activeSpan140) n11845_0_0t6
private theorem n11845_0_0j7 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t7
private theorem n11845_0_0j8 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t8
private theorem n11845_0_0j9 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11845_0_0v (by simp) n11845_0_0t9
private theorem n11845_0_0j4 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11845_valid endpointValue11846_valid endpointPass11845_4
private theorem n11845_0_0j10 : SpanFeatureComponent (atomOwner ⟨11845,by decide⟩) 140 (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) (⟨99278867,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11845_valid endpointValue11846_valid endpointPass11845_10
theorem atomReplay11845 : Numerics.SpanFeatureBounds (atomOwner ⟨11845,by decide⟩) (atomSpan ⟨11845,by decide⟩) (atomLeft ⟨11845,by decide⟩) (atomRight ⟨11845,by decide⟩) := by
  have hs : atomSpan ⟨11845,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11845,by decide⟩ = (⟨31768841573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11845,by decide⟩ = (⟨99278867,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11845_0_0j0
  · exact n11845_0_0j1
  · exact n11845_0_0j2
  · exact n11845_0_0j3
  · exact n11845_0_0j4
  · exact n11845_0_0j5
  · exact n11845_0_0j6
  · exact n11845_0_0j7
  · exact n11845_0_0j8
  · exact n11845_0_0j9
  · exact n11845_0_0j10
private theorem n11846_0_0j0 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t0
private theorem n11846_0_0j1 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t1
private theorem n11846_0_0j2 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t2
private theorem n11846_0_0j3 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t3
private theorem n11846_0_0j5 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t5
private theorem n11846_0_0j6 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11846_0_0v (fun _ => activeSpan140) n11846_0_0t6
private theorem n11846_0_0j7 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t7
private theorem n11846_0_0j8 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t8
private theorem n11846_0_0j9 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11846_0_0v (by simp) n11846_0_0t9
private theorem n11846_0_0j4 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11846_valid endpointValue11847_valid endpointPass11846_4
private theorem n11846_0_0j10 : SpanFeatureComponent (atomOwner ⟨11846,by decide⟩) 140 (⟨99278867,141557760,by decide,by decide⟩ : ℚ) (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11846_valid endpointValue11847_valid endpointPass11846_10
theorem atomReplay11846 : Numerics.SpanFeatureBounds (atomOwner ⟨11846,by decide⟩) (atomSpan ⟨11846,by decide⟩) (atomLeft ⟨11846,by decide⟩) (atomRight ⟨11846,by decide⟩) := by
  have hs : atomSpan ⟨11846,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11846,by decide⟩ = (⟨99278867,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11846,by decide⟩ = (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11846_0_0j0
  · exact n11846_0_0j1
  · exact n11846_0_0j2
  · exact n11846_0_0j3
  · exact n11846_0_0j4
  · exact n11846_0_0j5
  · exact n11846_0_0j6
  · exact n11846_0_0j7
  · exact n11846_0_0j8
  · exact n11846_0_0j9
  · exact n11846_0_0j10
private theorem n11847_0_0j0 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t0
private theorem n11847_0_0j1 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t1
private theorem n11847_0_0j2 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t2
private theorem n11847_0_0j3 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t3
private theorem n11847_0_0j5 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t5
private theorem n11847_0_0j6 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11847_0_0v (fun _ => activeSpan140) n11847_0_0t6
private theorem n11847_0_0j7 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t7
private theorem n11847_0_0j8 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t8
private theorem n11847_0_0j9 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11847_0_0v (by simp) n11847_0_0t9
private theorem n11847_0_0j4 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11847_valid endpointValue11848_valid endpointPass11847_4
private theorem n11847_0_0j10 : SpanFeatureComponent (atomOwner ⟨11847,by decide⟩) 140 (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) (⟨158850157,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11847_valid endpointValue11848_valid endpointPass11847_10
theorem atomReplay11847 : Numerics.SpanFeatureBounds (atomOwner ⟨11847,by decide⟩) (atomSpan ⟨11847,by decide⟩) (atomLeft ⟨11847,by decide⟩) (atomRight ⟨11847,by decide⟩) := by
  have hs : atomSpan ⟨11847,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11847,by decide⟩ = (⟨1176653113,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11847,by decide⟩ = (⟨158850157,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11847_0_0j0
  · exact n11847_0_0j1
  · exact n11847_0_0j2
  · exact n11847_0_0j3
  · exact n11847_0_0j4
  · exact n11847_0_0j5
  · exact n11847_0_0j6
  · exact n11847_0_0j7
  · exact n11847_0_0j8
  · exact n11847_0_0j9
  · exact n11847_0_0j10
private theorem n11848_0_0j0 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t0
private theorem n11848_0_0j1 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t1
private theorem n11848_0_0j2 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t2
private theorem n11848_0_0j3 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t3
private theorem n11848_0_0j5 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t5
private theorem n11848_0_0j6 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11848_0_0v (fun _ => activeSpan140) n11848_0_0t6
private theorem n11848_0_0j7 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t7
private theorem n11848_0_0j8 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t8
private theorem n11848_0_0j9 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11848_0_0v (by simp) n11848_0_0t9
private theorem n11848_0_0j4 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11848_valid endpointValue11849_valid endpointPass11848_4
private theorem n11848_0_0j10 : SpanFeatureComponent (atomOwner ⟨11848,by decide⟩) 140 (⟨158850157,226492416,by decide,by decide⟩ : ℚ) (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11848_valid endpointValue11849_valid endpointPass11848_10
theorem atomReplay11848 : Numerics.SpanFeatureBounds (atomOwner ⟨11848,by decide⟩) (atomSpan ⟨11848,by decide⟩) (atomLeft ⟨11848,by decide⟩) (atomRight ⟨11848,by decide⟩) := by
  have hs : atomSpan ⟨11848,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11848,by decide⟩ = (⟨158850157,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11848,by decide⟩ = (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11848_0_0j0
  · exact n11848_0_0j1
  · exact n11848_0_0j2
  · exact n11848_0_0j3
  · exact n11848_0_0j4
  · exact n11848_0_0j5
  · exact n11848_0_0j6
  · exact n11848_0_0j7
  · exact n11848_0_0j8
  · exact n11848_0_0j9
  · exact n11848_0_0j10
private theorem n11849_0_0j0 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t0
private theorem n11849_0_0j1 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t1
private theorem n11849_0_0j2 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t2
private theorem n11849_0_0j3 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t3
private theorem n11849_0_0j5 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t5
private theorem n11849_0_0j6 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11849_0_0v (fun _ => activeSpan140) n11849_0_0t6
private theorem n11849_0_0j7 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t7
private theorem n11849_0_0j8 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t8
private theorem n11849_0_0j9 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11849_0_0v (by simp) n11849_0_0t9
private theorem n11849_0_0j4 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11849_valid endpointValue11850_valid endpointPass11849_4
private theorem n11849_0_0j10 : SpanFeatureComponent (atomOwner ⟨11849,by decide⟩) 140 (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) (⟨2298237,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11849_valid endpointValue11850_valid endpointPass11849_10
theorem atomReplay11849 : Numerics.SpanFeatureBounds (atomOwner ⟨11849,by decide⟩) (atomSpan ⟨11849,by decide⟩) (atomLeft ⟨11849,by decide⟩) (atomRight ⟨11849,by decide⟩) := by
  have hs : atomSpan ⟨11849,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11849,by decide⟩ = (⟨31770429481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11849,by decide⟩ = (⟨2298237,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11849_0_0j0
  · exact n11849_0_0j1
  · exact n11849_0_0j2
  · exact n11849_0_0j3
  · exact n11849_0_0j4
  · exact n11849_0_0j5
  · exact n11849_0_0j6
  · exact n11849_0_0j7
  · exact n11849_0_0j8
  · exact n11849_0_0j9
  · exact n11849_0_0j10
private theorem n11850_0_0j0 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t0
private theorem n11850_0_0j1 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t1
private theorem n11850_0_0j2 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t2
private theorem n11850_0_0j3 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t3
private theorem n11850_0_0j5 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t5
private theorem n11850_0_0j6 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11850_0_0v (fun _ => activeSpan140) n11850_0_0t6
private theorem n11850_0_0j7 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t7
private theorem n11850_0_0j8 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t8
private theorem n11850_0_0j9 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11850_0_0v (by simp) n11850_0_0t9
private theorem n11850_0_0j4 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11850_valid endpointValue11851_valid endpointPass11850_4
private theorem n11850_0_0j10 : SpanFeatureComponent (atomOwner ⟨11850,by decide⟩) 140 (⟨2298237,3276800,by decide,by decide⟩ : ℚ) (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11850_valid endpointValue11851_valid endpointPass11850_10
theorem atomReplay11850 : Numerics.SpanFeatureBounds (atomOwner ⟨11850,by decide⟩) (atomSpan ⟨11850,by decide⟩) (atomLeft ⟨11850,by decide⟩) (atomRight ⟨11850,by decide⟩) := by
  have hs : atomSpan ⟨11850,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11850,by decide⟩ = (⟨2298237,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11850,by decide⟩ = (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11850_0_0j0
  · exact n11850_0_0j1
  · exact n11850_0_0j2
  · exact n11850_0_0j3
  · exact n11850_0_0j4
  · exact n11850_0_0j5
  · exact n11850_0_0j6
  · exact n11850_0_0j7
  · exact n11850_0_0j8
  · exact n11850_0_0j9
  · exact n11850_0_0j10
private theorem n11851_0_0j0 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t0
private theorem n11851_0_0j1 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t1
private theorem n11851_0_0j2 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t2
private theorem n11851_0_0j3 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t3
private theorem n11851_0_0j5 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t5
private theorem n11851_0_0j6 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11851_0_0v (fun _ => activeSpan140) n11851_0_0t6
private theorem n11851_0_0j7 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t7
private theorem n11851_0_0j8 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t8
private theorem n11851_0_0j9 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11851_0_0v (by simp) n11851_0_0t9
private theorem n11851_0_0j4 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11851_valid endpointValue11852_valid endpointPass11851_4
private theorem n11851_0_0j10 : SpanFeatureComponent (atomOwner ⟨11851,by decide⟩) 140 (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11851_valid endpointValue11852_valid endpointPass11851_10
theorem atomReplay11851 : Numerics.SpanFeatureBounds (atomOwner ⟨11851,by decide⟩) (atomSpan ⟨11851,by decide⟩) (atomLeft ⟨11851,by decide⟩) (atomRight ⟨11851,by decide⟩) := by
  have hs : atomSpan ⟨11851,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11851,by decide⟩ = (⟨6354245563,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11851,by decide⟩ = (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11851_0_0j0
  · exact n11851_0_0j1
  · exact n11851_0_0j2
  · exact n11851_0_0j3
  · exact n11851_0_0j4
  · exact n11851_0_0j5
  · exact n11851_0_0j6
  · exact n11851_0_0j7
  · exact n11851_0_0j8
  · exact n11851_0_0j9
  · exact n11851_0_0j10
private theorem n11852_0_0j0 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t0
private theorem n11852_0_0j1 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t1
private theorem n11852_0_0j2 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t2
private theorem n11852_0_0j3 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t3
private theorem n11852_0_0j5 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t5
private theorem n11852_0_0j6 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11852_0_0v (fun _ => activeSpan140) n11852_0_0t6
private theorem n11852_0_0j7 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t7
private theorem n11852_0_0j8 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t8
private theorem n11852_0_0j9 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11852_0_0v (by simp) n11852_0_0t9
private theorem n11852_0_0j4 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11852_valid endpointValue11853_valid endpointPass11852_4
private theorem n11852_0_0j10 : SpanFeatureComponent (atomOwner ⟨11852,by decide⟩) 140 (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) (⟨235348363,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11852_valid endpointValue11853_valid endpointPass11852_10
theorem atomReplay11852 : Numerics.SpanFeatureBounds (atomOwner ⟨11852,by decide⟩) (atomSpan ⟨11852,by decide⟩) (atomLeft ⟨11852,by decide⟩) (atomRight ⟨11852,by decide⟩) := by
  have hs : atomSpan ⟨11852,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11852,by decide⟩ = (⟨3971453507,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11852,by decide⟩ = (⟨235348363,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11852_0_0j0
  · exact n11852_0_0j1
  · exact n11852_0_0j2
  · exact n11852_0_0j3
  · exact n11852_0_0j4
  · exact n11852_0_0j5
  · exact n11852_0_0j6
  · exact n11852_0_0j7
  · exact n11852_0_0j8
  · exact n11852_0_0j9
  · exact n11852_0_0j10
private theorem n11853_0_0j0 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t0
private theorem n11853_0_0j1 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t1
private theorem n11853_0_0j2 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t2
private theorem n11853_0_0j3 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t3
private theorem n11853_0_0j5 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t5
private theorem n11853_0_0j6 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11853_0_0v (fun _ => activeSpan140) n11853_0_0t6
private theorem n11853_0_0j7 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t7
private theorem n11853_0_0j8 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t8
private theorem n11853_0_0j9 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11853_0_0v (by simp) n11853_0_0t9
private theorem n11853_0_0j4 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11853_valid endpointValue11854_valid endpointPass11853_4
private theorem n11853_0_0j10 : SpanFeatureComponent (atomOwner ⟨11853,by decide⟩) 140 (⟨235348363,335544320,by decide,by decide⟩ : ℚ) (⟨496444229,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11853_valid endpointValue11854_valid endpointPass11853_10
theorem atomReplay11853 : Numerics.SpanFeatureBounds (atomOwner ⟨11853,by decide⟩) (atomSpan ⟨11853,by decide⟩) (atomLeft ⟨11853,by decide⟩) (atomRight ⟨11853,by decide⟩) := by
  have hs : atomSpan ⟨11853,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11853,by decide⟩ = (⟨235348363,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11853,by decide⟩ = (⟨496444229,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11853_0_0j0
  · exact n11853_0_0j1
  · exact n11853_0_0j2
  · exact n11853_0_0j3
  · exact n11853_0_0j4
  · exact n11853_0_0j5
  · exact n11853_0_0j6
  · exact n11853_0_0j7
  · exact n11853_0_0j8
  · exact n11853_0_0j9
  · exact n11853_0_0j10
private theorem n11854_0_0j0 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t0
private theorem n11854_0_0j1 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t1
private theorem n11854_0_0j2 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t2
private theorem n11854_0_0j3 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t3
private theorem n11854_0_0j5 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t5
private theorem n11854_0_0j6 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11854_0_0v (fun _ => activeSpan140) n11854_0_0t6
private theorem n11854_0_0j7 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t7
private theorem n11854_0_0j8 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t8
private theorem n11854_0_0j9 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11854_0_0v (by simp) n11854_0_0t9
private theorem n11854_0_0j4 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11854_valid endpointValue11855_valid endpointPass11854_4
private theorem n11854_0_0j10 : SpanFeatureComponent (atomOwner ⟨11854,by decide⟩) 140 (⟨496444229,707788800,by decide,by decide⟩ : ℚ) (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11854_valid endpointValue11855_valid endpointPass11854_10
theorem atomReplay11854 : Numerics.SpanFeatureBounds (atomOwner ⟨11854,by decide⟩) (atomSpan ⟨11854,by decide⟩) (atomLeft ⟨11854,by decide⟩) (atomRight ⟨11854,by decide⟩) := by
  have hs : atomSpan ⟨11854,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11854,by decide⟩ = (⟨496444229,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11854,by decide⟩ = (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11854_0_0j0
  · exact n11854_0_0j1
  · exact n11854_0_0j2
  · exact n11854_0_0j3
  · exact n11854_0_0j4
  · exact n11854_0_0j5
  · exact n11854_0_0j6
  · exact n11854_0_0j7
  · exact n11854_0_0j8
  · exact n11854_0_0j9
  · exact n11854_0_0j10
private theorem n11855_0_0j0 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t0
private theorem n11855_0_0j1 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t1
private theorem n11855_0_0j2 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t2
private theorem n11855_0_0j3 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t3
private theorem n11855_0_0j5 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t5
private theorem n11855_0_0j6 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11855_0_0v (fun _ => activeSpan140) n11855_0_0t6
private theorem n11855_0_0j7 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t7
private theorem n11855_0_0j8 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t8
private theorem n11855_0_0j9 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11855_0_0v (by simp) n11855_0_0t9
private theorem n11855_0_0j4 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11855_valid endpointValue11856_valid endpointPass11855_4
private theorem n11855_0_0j10 : SpanFeatureComponent (atomOwner ⟨11855,by decide⟩) 140 (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) (⟨29419663,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11855_valid endpointValue11856_valid endpointPass11855_10
theorem atomReplay11855 : Numerics.SpanFeatureBounds (atomOwner ⟨11855,by decide⟩) (atomSpan ⟨11855,by decide⟩) (atomLeft ⟨11855,by decide⟩) (atomRight ⟨11855,by decide⟩) := by
  have hs : atomSpan ⟨11855,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11855,by decide⟩ = (⟨31772833003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11855,by decide⟩ = (⟨29419663,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11855_0_0j0
  · exact n11855_0_0j1
  · exact n11855_0_0j2
  · exact n11855_0_0j3
  · exact n11855_0_0j4
  · exact n11855_0_0j5
  · exact n11855_0_0j6
  · exact n11855_0_0j7
  · exact n11855_0_0j8
  · exact n11855_0_0j9
  · exact n11855_0_0j10
private theorem n11856_0_0j0 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t0
private theorem n11856_0_0j1 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t1
private theorem n11856_0_0j2 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t2
private theorem n11856_0_0j3 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t3
private theorem n11856_0_0j5 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t5
private theorem n11856_0_0j6 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11856_0_0v (fun _ => activeSpan140) n11856_0_0t6
private theorem n11856_0_0j7 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t7
private theorem n11856_0_0j8 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t8
private theorem n11856_0_0j9 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11856_0_0v (by simp) n11856_0_0t9
private theorem n11856_0_0j4 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11856_valid endpointValue11857_valid endpointPass11856_4
private theorem n11856_0_0j10 : SpanFeatureComponent (atomOwner ⟨11856,by decide⟩) 140 (⟨29419663,41943040,by decide,by decide⟩ : ℚ) (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11856_valid endpointValue11857_valid endpointPass11856_10
theorem atomReplay11856 : Numerics.SpanFeatureBounds (atomOwner ⟨11856,by decide⟩) (atomSpan ⟨11856,by decide⟩) (atomLeft ⟨11856,by decide⟩) (atomRight ⟨11856,by decide⟩) := by
  have hs : atomSpan ⟨11856,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11856,by decide⟩ = (⟨29419663,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11856,by decide⟩ = (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11856_0_0j0
  · exact n11856_0_0j1
  · exact n11856_0_0j2
  · exact n11856_0_0j3
  · exact n11856_0_0j4
  · exact n11856_0_0j5
  · exact n11856_0_0j6
  · exact n11856_0_0j7
  · exact n11856_0_0j8
  · exact n11856_0_0j9
  · exact n11856_0_0j10
private theorem n11857_0_0j0 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t0
private theorem n11857_0_0j1 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t1
private theorem n11857_0_0j2 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t2
private theorem n11857_0_0j3 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t3
private theorem n11857_0_0j5 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t5
private theorem n11857_0_0j6 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11857_0_0v (fun _ => activeSpan140) n11857_0_0t6
private theorem n11857_0_0j7 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t7
private theorem n11857_0_0j8 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t8
private theorem n11857_0_0j9 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11857_0_0v (by simp) n11857_0_0t9
private theorem n11857_0_0j4 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11857_valid endpointValue11858_valid endpointPass11857_4
private theorem n11857_0_0j10 : SpanFeatureComponent (atomOwner ⟨11857,by decide⟩) 140 (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) (⟨1551467,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11857_valid endpointValue11858_valid endpointPass11857_10
theorem atomReplay11857 : Numerics.SpanFeatureBounds (atomOwner ⟨11857,by decide⟩) (atomSpan ⟨11857,by decide⟩) (atomLeft ⟨11857,by decide⟩) (atomRight ⟨11857,by decide⟩) := by
  have hs : atomSpan ⟨11857,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11857,by decide⟩ = (⟨31773639761,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11857,by decide⟩ = (⟨1551467,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11857_0_0j0
  · exact n11857_0_0j1
  · exact n11857_0_0j2
  · exact n11857_0_0j3
  · exact n11857_0_0j4
  · exact n11857_0_0j5
  · exact n11857_0_0j6
  · exact n11857_0_0j7
  · exact n11857_0_0j8
  · exact n11857_0_0j9
  · exact n11857_0_0j10
private theorem n11858_0_0j0 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t0
private theorem n11858_0_0j1 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t1
private theorem n11858_0_0j2 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t2
private theorem n11858_0_0j3 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t3
private theorem n11858_0_0j5 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t5
private theorem n11858_0_0j6 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11858_0_0v (fun _ => activeSpan140) n11858_0_0t6
private theorem n11858_0_0j7 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t7
private theorem n11858_0_0j8 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t8
private theorem n11858_0_0j9 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11858_0_0v (by simp) n11858_0_0t9
private theorem n11858_0_0j4 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11858_valid endpointValue11859_valid endpointPass11858_4
private theorem n11858_0_0j10 : SpanFeatureComponent (atomOwner ⟨11858,by decide⟩) 140 (⟨1551467,2211840,by decide,by decide⟩ : ℚ) (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11858_valid endpointValue11859_valid endpointPass11858_10
theorem atomReplay11858 : Numerics.SpanFeatureBounds (atomOwner ⟨11858,by decide⟩) (atomSpan ⟨11858,by decide⟩) (atomLeft ⟨11858,by decide⟩) (atomRight ⟨11858,by decide⟩) := by
  have hs : atomSpan ⟨11858,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11858,by decide⟩ = (⟨1551467,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11858,by decide⟩ = (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11858_0_0j0
  · exact n11858_0_0j1
  · exact n11858_0_0j2
  · exact n11858_0_0j3
  · exact n11858_0_0j4
  · exact n11858_0_0j5
  · exact n11858_0_0j6
  · exact n11858_0_0j7
  · exact n11858_0_0j8
  · exact n11858_0_0j9
  · exact n11858_0_0j10
private theorem n11859_0_0j0 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t0
private theorem n11859_0_0j1 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t1
private theorem n11859_0_0j2 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t2
private theorem n11859_0_0j3 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t3
private theorem n11859_0_0j5 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t5
private theorem n11859_0_0j6 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11859_0_0v (fun _ => activeSpan140) n11859_0_0t6
private theorem n11859_0_0j7 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t7
private theorem n11859_0_0j8 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t8
private theorem n11859_0_0j9 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11859_0_0v (by simp) n11859_0_0t9
private theorem n11859_0_0j4 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11859_valid endpointValue11860_valid endpointPass11859_4
private theorem n11859_0_0j10 : SpanFeatureComponent (atomOwner ⟨11859,by decide⟩) 140 (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11859_valid endpointValue11860_valid endpointPass11859_10
theorem atomReplay11859 : Numerics.SpanFeatureBounds (atomOwner ⟨11859,by decide⟩) (atomSpan ⟨11859,by decide⟩) (atomLeft ⟨11859,by decide⟩) (atomRight ⟨11859,by decide⟩) := by
  have hs : atomSpan ⟨11859,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11859,by decide⟩ = (⟨1176831453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11859,by decide⟩ = (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11859_0_0j0
  · exact n11859_0_0j1
  · exact n11859_0_0j2
  · exact n11859_0_0j3
  · exact n11859_0_0j4
  · exact n11859_0_0j5
  · exact n11859_0_0j6
  · exact n11859_0_0j7
  · exact n11859_0_0j8
  · exact n11859_0_0j9
  · exact n11859_0_0j10
private theorem n11860_0_0j0 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t0
private theorem n11860_0_0j1 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t1
private theorem n11860_0_0j2 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t2
private theorem n11860_0_0j3 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t3
private theorem n11860_0_0j5 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t5
private theorem n11860_0_0j6 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11860_0_0v (fun _ => activeSpan140) n11860_0_0t6
private theorem n11860_0_0j7 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t7
private theorem n11860_0_0j8 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t8
private theorem n11860_0_0j9 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11860_0_0v (by simp) n11860_0_0t9
private theorem n11860_0_0j4 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11860_valid endpointValue11861_valid endpointPass11860_4
private theorem n11860_0_0j10 : SpanFeatureComponent (atomOwner ⟨11860,by decide⟩) 140 (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11860_valid endpointValue11861_valid endpointPass11860_10
theorem atomReplay11860 : Numerics.SpanFeatureBounds (atomOwner ⟨11860,by decide⟩) (atomSpan ⟨11860,by decide⟩) (atomLeft ⟨11860,by decide⟩) (atomRight ⟨11860,by decide⟩) := by
  have hs : atomSpan ⟨11860,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11860,by decide⟩ = (⟨3971856871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11860,by decide⟩ = (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11860_0_0j0
  · exact n11860_0_0j1
  · exact n11860_0_0j2
  · exact n11860_0_0j3
  · exact n11860_0_0j4
  · exact n11860_0_0j5
  · exact n11860_0_0j6
  · exact n11860_0_0j7
  · exact n11860_0_0j8
  · exact n11860_0_0j9
  · exact n11860_0_0j10
private theorem n11861_0_0j0 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t0
private theorem n11861_0_0j1 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t1
private theorem n11861_0_0j2 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t2
private theorem n11861_0_0j3 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t3
private theorem n11861_0_0j5 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t5
private theorem n11861_0_0j6 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11861_0_0v (fun _ => activeSpan140) n11861_0_0t6
private theorem n11861_0_0j7 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t7
private theorem n11861_0_0j8 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t8
private theorem n11861_0_0j9 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11861_0_0v (by simp) n11861_0_0t9
private theorem n11861_0_0j4 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11861_valid endpointValue11862_valid endpointPass11861_4
private theorem n11861_0_0j10 : SpanFeatureComponent (atomOwner ⟨11861,by decide⟩) 140 (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) (⟨18388697,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11861_valid endpointValue11862_valid endpointPass11861_10
theorem atomReplay11861 : Numerics.SpanFeatureBounds (atomOwner ⟨11861,by decide⟩) (atomSpan ⟨11861,by decide⟩) (atomLeft ⟨11861,by decide⟩) (atomRight ⟨11861,by decide⟩) := by
  have hs : atomSpan ⟨11861,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11861,by decide⟩ = (⟨6355052273,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11861,by decide⟩ = (⟨18388697,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11861_0_0j0
  · exact n11861_0_0j1
  · exact n11861_0_0j2
  · exact n11861_0_0j3
  · exact n11861_0_0j4
  · exact n11861_0_0j5
  · exact n11861_0_0j6
  · exact n11861_0_0j7
  · exact n11861_0_0j8
  · exact n11861_0_0j9
  · exact n11861_0_0j10
private theorem n11862_0_0j0 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t0
private theorem n11862_0_0j1 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t1
private theorem n11862_0_0j2 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t2
private theorem n11862_0_0j3 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t3
private theorem n11862_0_0j5 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t5
private theorem n11862_0_0j6 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11862_0_0v (fun _ => activeSpan140) n11862_0_0t6
private theorem n11862_0_0j7 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t7
private theorem n11862_0_0j8 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t8
private theorem n11862_0_0j9 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11862_0_0v (by simp) n11862_0_0t9
private theorem n11862_0_0j4 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11862_valid endpointValue11863_valid endpointPass11862_4
private theorem n11862_0_0j10 : SpanFeatureComponent (atomOwner ⟨11862,by decide⟩) 140 (⟨18388697,26214400,by decide,by decide⟩ : ℚ) (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11862_valid endpointValue11863_valid endpointPass11862_10
theorem atomReplay11862 : Numerics.SpanFeatureBounds (atomOwner ⟨11862,by decide⟩) (atomSpan ⟨11862,by decide⟩) (atomLeft ⟨11862,by decide⟩) (atomRight ⟨11862,by decide⟩) := by
  have hs : atomSpan ⟨11862,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11862,by decide⟩ = (⟨18388697,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11862,by decide⟩ = (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11862_0_0j0
  · exact n11862_0_0j1
  · exact n11862_0_0j2
  · exact n11862_0_0j3
  · exact n11862_0_0j4
  · exact n11862_0_0j5
  · exact n11862_0_0j6
  · exact n11862_0_0j7
  · exact n11862_0_0j8
  · exact n11862_0_0j9
  · exact n11862_0_0j10
private theorem n11863_0_0j0 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t0
private theorem n11863_0_0j1 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t1
private theorem n11863_0_0j2 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t2
private theorem n11863_0_0j3 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t3
private theorem n11863_0_0j5 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t5
private theorem n11863_0_0j6 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11863_0_0v (fun _ => activeSpan140) n11863_0_0t6
private theorem n11863_0_0j7 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t7
private theorem n11863_0_0j8 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t8
private theorem n11863_0_0j9 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11863_0_0v (by simp) n11863_0_0t9
private theorem n11863_0_0j4 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11863_valid endpointValue11864_valid endpointPass11863_4
private theorem n11863_0_0j10 : SpanFeatureComponent (atomOwner ⟨11863,by decide⟩) 140 (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11863_valid endpointValue11864_valid endpointPass11863_10
theorem atomReplay11863 : Numerics.SpanFeatureBounds (atomOwner ⟨11863,by decide⟩) (atomSpan ⟨11863,by decide⟩) (atomLeft ⟨11863,by decide⟩) (atomRight ⟨11863,by decide⟩) := by
  have hs : atomSpan ⟨11863,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11863,by decide⟩ = (⟨6355215223,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11863,by decide⟩ = (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11863_0_0j0
  · exact n11863_0_0j1
  · exact n11863_0_0j2
  · exact n11863_0_0j3
  · exact n11863_0_0j4
  · exact n11863_0_0j5
  · exact n11863_0_0j6
  · exact n11863_0_0j7
  · exact n11863_0_0j8
  · exact n11863_0_0j9
  · exact n11863_0_0j10
private theorem n11864_0_0j0 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t0
private theorem n11864_0_0j1 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t1
private theorem n11864_0_0j2 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t2
private theorem n11864_0_0j3 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t3
private theorem n11864_0_0j5 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t5
private theorem n11864_0_0j6 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11864_0_0v (fun _ => activeSpan140) n11864_0_0t6
private theorem n11864_0_0j7 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t7
private theorem n11864_0_0j8 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t8
private theorem n11864_0_0j9 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11864_0_0v (by simp) n11864_0_0t9
private theorem n11864_0_0j4 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11864_valid endpointValue11865_valid endpointPass11864_4
private theorem n11864_0_0j10 : SpanFeatureComponent (atomOwner ⟨11864,by decide⟩) 140 (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11864_valid endpointValue11865_valid endpointPass11864_10
theorem atomReplay11864 : Numerics.SpanFeatureBounds (atomOwner ⟨11864,by decide⟩) (atomSpan ⟨11864,by decide⟩) (atomLeft ⟨11864,by decide⟩) (atomRight ⟨11864,by decide⟩) := by
  have hs : atomSpan ⟨11864,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11864,by decide⟩ = (⟨3972060557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11864,by decide⟩ = (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11864_0_0j0
  · exact n11864_0_0j1
  · exact n11864_0_0j2
  · exact n11864_0_0j3
  · exact n11864_0_0j4
  · exact n11864_0_0j5
  · exact n11864_0_0j6
  · exact n11864_0_0j7
  · exact n11864_0_0j8
  · exact n11864_0_0j9
  · exact n11864_0_0j10
private theorem n11865_0_0j0 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t0
private theorem n11865_0_0j1 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t1
private theorem n11865_0_0j2 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t2
private theorem n11865_0_0j3 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t3
private theorem n11865_0_0j5 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t5
private theorem n11865_0_0j6 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11865_0_0v (fun _ => activeSpan140) n11865_0_0t6
private theorem n11865_0_0j7 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t7
private theorem n11865_0_0j8 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t8
private theorem n11865_0_0j9 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11865_0_0v (by simp) n11865_0_0t9
private theorem n11865_0_0j4 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11865_valid endpointValue11866_valid endpointPass11865_4
private theorem n11865_0_0j10 : SpanFeatureComponent (atomOwner ⟨11865,by decide⟩) 140 (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) (⟨12413009,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11865_valid endpointValue11866_valid endpointPass11865_10
theorem atomReplay11865 : Numerics.SpanFeatureBounds (atomOwner ⟨11865,by decide⟩) (atomSpan ⟨11865,by decide⟩) (atomLeft ⟨11865,by decide⟩) (atomRight ⟨11865,by decide⟩) := by
  have hs : atomSpan ⟨11865,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11865,by decide⟩ = (⟨1176921979,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11865,by decide⟩ = (⟨12413009,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11865_0_0j0
  · exact n11865_0_0j1
  · exact n11865_0_0j2
  · exact n11865_0_0j3
  · exact n11865_0_0j4
  · exact n11865_0_0j5
  · exact n11865_0_0j6
  · exact n11865_0_0j7
  · exact n11865_0_0j8
  · exact n11865_0_0j9
  · exact n11865_0_0j10
private theorem n11866_0_0j0 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t0
private theorem n11866_0_0j1 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t1
private theorem n11866_0_0j2 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t2
private theorem n11866_0_0j3 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t3
private theorem n11866_0_0j5 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t5
private theorem n11866_0_0j6 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11866_0_0v (fun _ => activeSpan140) n11866_0_0t6
private theorem n11866_0_0j7 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t7
private theorem n11866_0_0j8 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t8
private theorem n11866_0_0j9 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11866_0_0v (by simp) n11866_0_0t9
private theorem n11866_0_0j4 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11866_valid endpointValue11867_valid endpointPass11866_4
private theorem n11866_0_0j10 : SpanFeatureComponent (atomOwner ⟨11866,by decide⟩) 140 (⟨12413009,17694720,by decide,by decide⟩ : ℚ) (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11866_valid endpointValue11867_valid endpointPass11866_10
theorem atomReplay11866 : Numerics.SpanFeatureBounds (atomOwner ⟨11866,by decide⟩) (atomSpan ⟨11866,by decide⟩) (atomLeft ⟨11866,by decide⟩) (atomRight ⟨11866,by decide⟩) := by
  have hs : atomSpan ⟨11866,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11866,by decide⟩ = (⟨12413009,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11866,by decide⟩ = (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11866_0_0j0
  · exact n11866_0_0j1
  · exact n11866_0_0j2
  · exact n11866_0_0j3
  · exact n11866_0_0j4
  · exact n11866_0_0j5
  · exact n11866_0_0j6
  · exact n11866_0_0j7
  · exact n11866_0_0j8
  · exact n11866_0_0j9
  · exact n11866_0_0j10
private theorem n11867_0_0j0 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t0
private theorem n11867_0_0j1 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t1
private theorem n11867_0_0j2 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t2
private theorem n11867_0_0j3 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t3
private theorem n11867_0_0j5 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t5
private theorem n11867_0_0j6 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11867_0_0v (fun _ => activeSpan140) n11867_0_0t6
private theorem n11867_0_0j7 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t7
private theorem n11867_0_0j8 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t8
private theorem n11867_0_0j9 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11867_0_0v (by simp) n11867_0_0t9
private theorem n11867_0_0j4 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11867_valid endpointValue11868_valid endpointPass11867_4
private theorem n11867_0_0j10 : SpanFeatureComponent (atomOwner ⟨11867,by decide⟩) 140 (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) (⟨29424189,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11867_valid endpointValue11868_valid endpointPass11867_10
theorem atomReplay11867 : Numerics.SpanFeatureBounds (atomOwner ⟨11867,by decide⟩) (atomSpan ⟨11867,by decide⟩) (atomLeft ⟨11867,by decide⟩) (atomRight ⟨11867,by decide⟩) := by
  have hs : atomSpan ⟨11867,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11867,by decide⟩ = (⟨31777713271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11867,by decide⟩ = (⟨29424189,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11867_0_0j0
  · exact n11867_0_0j1
  · exact n11867_0_0j2
  · exact n11867_0_0j3
  · exact n11867_0_0j4
  · exact n11867_0_0j5
  · exact n11867_0_0j6
  · exact n11867_0_0j7
  · exact n11867_0_0j8
  · exact n11867_0_0j9
  · exact n11867_0_0j10
private theorem n11868_0_0j0 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t0
private theorem n11868_0_0j1 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t1
private theorem n11868_0_0j2 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t2
private theorem n11868_0_0j3 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t3
private theorem n11868_0_0j5 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t5
private theorem n11868_0_0j6 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11868_0_0v (fun _ => activeSpan140) n11868_0_0t6
private theorem n11868_0_0j7 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t7
private theorem n11868_0_0j8 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t8
private theorem n11868_0_0j9 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11868_0_0v (by simp) n11868_0_0t9
private theorem n11868_0_0j4 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11868_valid endpointValue11869_valid endpointPass11868_4
private theorem n11868_0_0j10 : SpanFeatureComponent (atomOwner ⟨11868,by decide⟩) 140 (⟨29424189,41943040,by decide,by decide⟩ : ℚ) (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11868_valid endpointValue11869_valid endpointPass11868_10
theorem atomReplay11868 : Numerics.SpanFeatureBounds (atomOwner ⟨11868,by decide⟩) (atomSpan ⟨11868,by decide⟩) (atomLeft ⟨11868,by decide⟩) (atomRight ⟨11868,by decide⟩) := by
  have hs : atomSpan ⟨11868,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11868,by decide⟩ = (⟨29424189,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11868,by decide⟩ = (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11868_0_0j0
  · exact n11868_0_0j1
  · exact n11868_0_0j2
  · exact n11868_0_0j3
  · exact n11868_0_0j4
  · exact n11868_0_0j5
  · exact n11868_0_0j6
  · exact n11868_0_0j7
  · exact n11868_0_0j8
  · exact n11868_0_0j9
  · exact n11868_0_0j10
private theorem n11869_0_0j0 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t0
private theorem n11869_0_0j1 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t1
private theorem n11869_0_0j2 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t2
private theorem n11869_0_0j3 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t3
private theorem n11869_0_0j5 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t5
private theorem n11869_0_0j6 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11869_0_0v (fun _ => activeSpan140) n11869_0_0t6
private theorem n11869_0_0j7 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t7
private theorem n11869_0_0j8 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t8
private theorem n11869_0_0j9 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11869_0_0v (by simp) n11869_0_0t9
private theorem n11869_0_0j4 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11869_valid endpointValue11870_valid endpointPass11869_4
private theorem n11869_0_0j10 : SpanFeatureComponent (atomOwner ⟨11869,by decide⟩) 140 (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) (⟨496546057,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11869_valid endpointValue11870_valid endpointPass11869_10
theorem atomReplay11869 : Numerics.SpanFeatureBounds (atomOwner ⟨11869,by decide⟩) (atomSpan ⟨11869,by decide⟩) (atomLeft ⟨11869,by decide⟩) (atomRight ⟨11869,by decide⟩) := by
  have hs : atomSpan ⟨11869,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11869,by decide⟩ = (⟨31778535581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11869,by decide⟩ = (⟨496546057,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11869_0_0j0
  · exact n11869_0_0j1
  · exact n11869_0_0j2
  · exact n11869_0_0j3
  · exact n11869_0_0j4
  · exact n11869_0_0j5
  · exact n11869_0_0j6
  · exact n11869_0_0j7
  · exact n11869_0_0j8
  · exact n11869_0_0j9
  · exact n11869_0_0j10
private theorem n11870_0_0j0 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t0
private theorem n11870_0_0j1 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t1
private theorem n11870_0_0j2 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t2
private theorem n11870_0_0j3 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t3
private theorem n11870_0_0j5 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t5
private theorem n11870_0_0j6 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11870_0_0v (fun _ => activeSpan140) n11870_0_0t6
private theorem n11870_0_0j7 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t7
private theorem n11870_0_0j8 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t8
private theorem n11870_0_0j9 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11870_0_0v (by simp) n11870_0_0t9
private theorem n11870_0_0j4 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11870_valid endpointValue11871_valid endpointPass11870_4
private theorem n11870_0_0j10 : SpanFeatureComponent (atomOwner ⟨11870,by decide⟩) 140 (⟨496546057,707788800,by decide,by decide⟩ : ℚ) (⟨235402669,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11870_valid endpointValue11871_valid endpointPass11870_10
theorem atomReplay11870 : Numerics.SpanFeatureBounds (atomOwner ⟨11870,by decide⟩) (atomSpan ⟨11870,by decide⟩) (atomLeft ⟨11870,by decide⟩) (atomRight ⟨11870,by decide⟩) := by
  have hs : atomSpan ⟨11870,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11870,by decide⟩ = (⟨496546057,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11870,by decide⟩ = (⟨235402669,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11870_0_0j0
  · exact n11870_0_0j1
  · exact n11870_0_0j2
  · exact n11870_0_0j3
  · exact n11870_0_0j4
  · exact n11870_0_0j5
  · exact n11870_0_0j6
  · exact n11870_0_0j7
  · exact n11870_0_0j8
  · exact n11870_0_0j9
  · exact n11870_0_0j10
private theorem n11871_0_0j0 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t0
private theorem n11871_0_0j1 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t1
private theorem n11871_0_0j2 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t2
private theorem n11871_0_0j3 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t3
private theorem n11871_0_0j5 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t5
private theorem n11871_0_0j6 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11871_0_0v (fun _ => activeSpan140) n11871_0_0t6
private theorem n11871_0_0j7 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t7
private theorem n11871_0_0j8 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t8
private theorem n11871_0_0j9 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11871_0_0v (by simp) n11871_0_0t9
private theorem n11871_0_0j4 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11871_valid endpointValue11872_valid endpointPass11871_4
private theorem n11871_0_0j10 : SpanFeatureComponent (atomOwner ⟨11871,by decide⟩) 140 (⟨235402669,335544320,by decide,by decide⟩ : ℚ) (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11871_valid endpointValue11872_valid endpointPass11871_10
theorem atomReplay11871 : Numerics.SpanFeatureBounds (atomOwner ⟨11871,by decide⟩) (atomSpan ⟨11871,by decide⟩) (atomLeft ⟨11871,by decide⟩) (atomRight ⟨11871,by decide⟩) := by
  have hs : atomSpan ⟨11871,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11871,by decide⟩ = (⟨235402669,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11871,by decide⟩ = (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11871_0_0j0
  · exact n11871_0_0j1
  · exact n11871_0_0j2
  · exact n11871_0_0j3
  · exact n11871_0_0j4
  · exact n11871_0_0j5
  · exact n11871_0_0j6
  · exact n11871_0_0j7
  · exact n11871_0_0j8
  · exact n11871_0_0j9
  · exact n11871_0_0j10

theorem replayPart370 : CoversIndices AtomReplayed 11840 11872 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11840 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11840
  · intro h
    exact atomReplay11841
  · intro h
    exact atomReplay11842
  · intro h
    exact atomReplay11843
  · intro h
    exact atomReplay11844
  · intro h
    exact atomReplay11845
  · intro h
    exact atomReplay11846
  · intro h
    exact atomReplay11847
  · intro h
    exact atomReplay11848
  · intro h
    exact atomReplay11849
  · intro h
    exact atomReplay11850
  · intro h
    exact atomReplay11851
  · intro h
    exact atomReplay11852
  · intro h
    exact atomReplay11853
  · intro h
    exact atomReplay11854
  · intro h
    exact atomReplay11855
  · intro h
    exact atomReplay11856
  · intro h
    exact atomReplay11857
  · intro h
    exact atomReplay11858
  · intro h
    exact atomReplay11859
  · intro h
    exact atomReplay11860
  · intro h
    exact atomReplay11861
  · intro h
    exact atomReplay11862
  · intro h
    exact atomReplay11863
  · intro h
    exact atomReplay11864
  · intro h
    exact atomReplay11865
  · intro h
    exact atomReplay11866
  · intro h
    exact atomReplay11867
  · intro h
    exact atomReplay11868
  · intro h
    exact atomReplay11869
  · intro h
    exact atomReplay11870
  · intro h
    exact atomReplay11871
end Frankl.CertificateFeature
