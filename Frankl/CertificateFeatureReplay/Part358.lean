import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part358
import Frankl.CertificateFeatureReplay.Part356
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11456_0_0j0 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t0
private theorem n11456_0_0j1 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t1
private theorem n11456_0_0j2 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t2
private theorem n11456_0_0j3 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t3
private theorem n11456_0_0j5 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t5
private theorem n11456_0_0j6 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11456_0_0v (fun _ => activeSpan139) n11456_0_0t6
private theorem n11456_0_0j7 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t7
private theorem n11456_0_0j8 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t8
private theorem n11456_0_0j9 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11456_0_0v (by simp) n11456_0_0t9
private theorem n11456_0_0j4 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11456_valid endpointValue11457_valid endpointPass11456_4
private theorem n11456_0_0j10 : SpanFeatureComponent (atomOwner ⟨11456,by decide⟩) 139 (⟨29252813,41943040,by decide,by decide⟩ : ℚ) (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11456_valid endpointValue11457_valid endpointPass11456_10
theorem atomReplay11456 : Numerics.SpanFeatureBounds (atomOwner ⟨11456,by decide⟩) (atomSpan ⟨11456,by decide⟩) (atomLeft ⟨11456,by decide⟩) (atomRight ⟨11456,by decide⟩) := by
  have hs : atomSpan ⟨11456,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11456,by decide⟩ = (⟨29252813,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11456,by decide⟩ = (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11456_0_0j0
  · exact n11456_0_0j1
  · exact n11456_0_0j2
  · exact n11456_0_0j3
  · exact n11456_0_0j4
  · exact n11456_0_0j5
  · exact n11456_0_0j6
  · exact n11456_0_0j7
  · exact n11456_0_0j8
  · exact n11456_0_0j9
  · exact n11456_0_0j10
private theorem n11457_0_0j0 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t0
private theorem n11457_0_0j1 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t1
private theorem n11457_0_0j2 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t2
private theorem n11457_0_0j3 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t3
private theorem n11457_0_0j5 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t5
private theorem n11457_0_0j6 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11457_0_0v (fun _ => activeSpan139) n11457_0_0t6
private theorem n11457_0_0j7 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t7
private theorem n11457_0_0j8 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t8
private theorem n11457_0_0j9 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11457_0_0v (by simp) n11457_0_0t9
private theorem n11457_0_0j4 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11457_valid endpointValue11458_valid endpointPass11457_4
private theorem n11457_0_0j10 : SpanFeatureComponent (atomOwner ⟨11457,by decide⟩) 139 (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) (⟨493655041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11457_valid endpointValue11458_valid endpointPass11457_10
theorem atomReplay11457 : Numerics.SpanFeatureBounds (atomOwner ⟨11457,by decide⟩) (atomSpan ⟨11457,by decide⟩) (atomLeft ⟨11457,by decide⟩) (atomRight ⟨11457,by decide⟩) := by
  have hs : atomSpan ⟨11457,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11457,by decide⟩ = (⟨31593480317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11457,by decide⟩ = (⟨493655041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11457_0_0j0
  · exact n11457_0_0j1
  · exact n11457_0_0j2
  · exact n11457_0_0j3
  · exact n11457_0_0j4
  · exact n11457_0_0j5
  · exact n11457_0_0j6
  · exact n11457_0_0j7
  · exact n11457_0_0j8
  · exact n11457_0_0j9
  · exact n11457_0_0j10
private theorem n11458_0_0j0 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t0
private theorem n11458_0_0j1 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t1
private theorem n11458_0_0j2 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t2
private theorem n11458_0_0j3 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t3
private theorem n11458_0_0j5 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t5
private theorem n11458_0_0j6 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11458_0_0v (fun _ => activeSpan139) n11458_0_0t6
private theorem n11458_0_0j7 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t7
private theorem n11458_0_0j8 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t8
private theorem n11458_0_0j9 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11458_0_0v (by simp) n11458_0_0t9
private theorem n11458_0_0j4 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11458_valid endpointValue11459_valid endpointPass11458_4
private theorem n11458_0_0j10 : SpanFeatureComponent (atomOwner ⟨11458,by decide⟩) 139 (⟨493655041,707788800,by decide,by decide⟩ : ℚ) (⟨234032333,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11458_valid endpointValue11459_valid endpointPass11458_10
theorem atomReplay11458 : Numerics.SpanFeatureBounds (atomOwner ⟨11458,by decide⟩) (atomSpan ⟨11458,by decide⟩) (atomLeft ⟨11458,by decide⟩) (atomRight ⟨11458,by decide⟩) := by
  have hs : atomSpan ⟨11458,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11458,by decide⟩ = (⟨493655041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11458,by decide⟩ = (⟨234032333,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11458_0_0j0
  · exact n11458_0_0j1
  · exact n11458_0_0j2
  · exact n11458_0_0j3
  · exact n11458_0_0j4
  · exact n11458_0_0j5
  · exact n11458_0_0j6
  · exact n11458_0_0j7
  · exact n11458_0_0j8
  · exact n11458_0_0j9
  · exact n11458_0_0j10
private theorem n11459_0_0j0 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t0
private theorem n11459_0_0j1 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t1
private theorem n11459_0_0j2 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t2
private theorem n11459_0_0j3 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t3
private theorem n11459_0_0j5 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t5
private theorem n11459_0_0j6 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11459_0_0v (fun _ => activeSpan139) n11459_0_0t6
private theorem n11459_0_0j7 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t7
private theorem n11459_0_0j8 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t8
private theorem n11459_0_0j9 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11459_0_0v (by simp) n11459_0_0t9
private theorem n11459_0_0j4 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11459_valid endpointValue11460_valid endpointPass11459_4
private theorem n11459_0_0j10 : SpanFeatureComponent (atomOwner ⟨11459,by decide⟩) 139 (⟨234032333,335544320,by decide,by decide⟩ : ℚ) (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11459_valid endpointValue11460_valid endpointPass11459_10
theorem atomReplay11459 : Numerics.SpanFeatureBounds (atomOwner ⟨11459,by decide⟩) (atomSpan ⟨11459,by decide⟩) (atomLeft ⟨11459,by decide⟩) (atomRight ⟨11459,by decide⟩) := by
  have hs : atomSpan ⟨11459,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11459,by decide⟩ = (⟨234032333,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11459,by decide⟩ = (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11459_0_0j0
  · exact n11459_0_0j1
  · exact n11459_0_0j2
  · exact n11459_0_0j3
  · exact n11459_0_0j4
  · exact n11459_0_0j5
  · exact n11459_0_0j6
  · exact n11459_0_0j7
  · exact n11459_0_0j8
  · exact n11459_0_0j9
  · exact n11459_0_0j10
private theorem n11460_0_0j0 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t0
private theorem n11460_0_0j1 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t1
private theorem n11460_0_0j2 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t2
private theorem n11460_0_0j3 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t3
private theorem n11460_0_0j5 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t5
private theorem n11460_0_0j6 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11460_0_0v (fun _ => activeSpan139) n11460_0_0t6
private theorem n11460_0_0j7 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t7
private theorem n11460_0_0j8 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t8
private theorem n11460_0_0j9 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11460_0_0v (by simp) n11460_0_0t9
private theorem n11460_0_0j4 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11460_valid endpointValue11461_valid endpointPass11460_4
private theorem n11460_0_0j10 : SpanFeatureComponent (atomOwner ⟨11460,by decide⟩) 139 (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11460_valid endpointValue11461_valid endpointPass11460_10
theorem atomReplay11460 : Numerics.SpanFeatureBounds (atomOwner ⟨11460,by decide⟩) (atomSpan ⟨11460,by decide⟩) (atomLeft ⟨11460,by decide⟩) (atomRight ⟨11460,by decide⟩) := by
  have hs : atomSpan ⟨11460,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11460,by decide⟩ = (⟨3949350913,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11460,by decide⟩ = (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11460_0_0j0
  · exact n11460_0_0j1
  · exact n11460_0_0j2
  · exact n11460_0_0j3
  · exact n11460_0_0j4
  · exact n11460_0_0j5
  · exact n11460_0_0j6
  · exact n11460_0_0j7
  · exact n11460_0_0j8
  · exact n11460_0_0j9
  · exact n11460_0_0j10
private theorem n11461_0_0j0 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t0
private theorem n11461_0_0j1 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t1
private theorem n11461_0_0j2 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t2
private theorem n11461_0_0j3 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t3
private theorem n11461_0_0j5 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t5
private theorem n11461_0_0j6 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11461_0_0v (fun _ => activeSpan139) n11461_0_0t6
private theorem n11461_0_0j7 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t7
private theorem n11461_0_0j8 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t8
private theorem n11461_0_0j9 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11461_0_0v (by simp) n11461_0_0t9
private theorem n11461_0_0j4 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11461_valid endpointValue11462_valid endpointPass11461_4
private theorem n11461_0_0j10 : SpanFeatureComponent (atomOwner ⟨11461,by decide⟩) 139 (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) (⟨279,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11461_valid endpointValue11462_valid endpointPass11461_10
theorem atomReplay11461 : Numerics.SpanFeatureBounds (atomOwner ⟨11461,by decide⟩) (atomSpan ⟨11461,by decide⟩) (atomLeft ⟨11461,by decide⟩) (atomRight ⟨11461,by decide⟩) := by
  have hs : atomSpan ⟨11461,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11461,by decide⟩ = (⟨6319049933,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11461,by decide⟩ = (⟨279,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11461_0_0j0
  · exact n11461_0_0j1
  · exact n11461_0_0j2
  · exact n11461_0_0j3
  · exact n11461_0_0j4
  · exact n11461_0_0j5
  · exact n11461_0_0j6
  · exact n11461_0_0j7
  · exact n11461_0_0j8
  · exact n11461_0_0j9
  · exact n11461_0_0j10
private theorem n11462_0_0j0 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t0
private theorem n11462_0_0j1 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t1
private theorem n11462_0_0j2 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t2
private theorem n11462_0_0j3 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t3
private theorem n11462_0_0j5 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t5
private theorem n11462_0_0j6 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11462_0_0v (fun _ => activeSpan139) n11462_0_0t6
private theorem n11462_0_0j7 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t7
private theorem n11462_0_0j8 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t8
private theorem n11462_0_0j9 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11462_0_0v (by simp) n11462_0_0t9
private theorem n11462_0_0j4 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11462_valid endpointValue11463_valid endpointPass11462_4
private theorem n11462_0_0j10 : SpanFeatureComponent (atomOwner ⟨11462,by decide⟩) 139 (⟨279,400,by decide,by decide⟩ : ℚ) (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11462_valid endpointValue11463_valid endpointPass11462_10
theorem atomReplay11462 : Numerics.SpanFeatureBounds (atomOwner ⟨11462,by decide⟩) (atomSpan ⟨11462,by decide⟩) (atomLeft ⟨11462,by decide⟩) (atomRight ⟨11462,by decide⟩) := by
  have hs : atomSpan ⟨11462,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11462,by decide⟩ = (⟨279,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11462,by decide⟩ = (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11462_0_0j0
  · exact n11462_0_0j1
  · exact n11462_0_0j2
  · exact n11462_0_0j3
  · exact n11462_0_0j4
  · exact n11462_0_0j5
  · exact n11462_0_0j6
  · exact n11462_0_0j7
  · exact n11462_0_0j8
  · exact n11462_0_0j9
  · exact n11462_0_0j10
private theorem n11463_0_0j0 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t0
private theorem n11463_0_0j1 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t1
private theorem n11463_0_0j2 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t2
private theorem n11463_0_0j3 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t3
private theorem n11463_0_0j5 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t5
private theorem n11463_0_0j6 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11463_0_0v (fun _ => activeSpan139) n11463_0_0t6
private theorem n11463_0_0j7 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t7
private theorem n11463_0_0j8 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t8
private theorem n11463_0_0j9 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11463_0_0v (by simp) n11463_0_0t9
private theorem n11463_0_0j4 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11463_valid endpointValue11464_valid endpointPass11463_4
private theorem n11463_0_0j10 : SpanFeatureComponent (atomOwner ⟨11463,by decide⟩) 139 (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11463_valid endpointValue11464_valid endpointPass11463_10
theorem atomReplay11463 : Numerics.SpanFeatureBounds (atomOwner ⟨11463,by decide⟩) (atomSpan ⟨11463,by decide⟩) (atomLeft ⟨11463,by decide⟩) (atomRight ⟨11463,by decide⟩) := by
  have hs : atomSpan ⟨11463,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11463,by decide⟩ = (⟨31596134399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11463,by decide⟩ = (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11463_0_0j0
  · exact n11463_0_0j1
  · exact n11463_0_0j2
  · exact n11463_0_0j3
  · exact n11463_0_0j4
  · exact n11463_0_0j5
  · exact n11463_0_0j6
  · exact n11463_0_0j7
  · exact n11463_0_0j8
  · exact n11463_0_0j9
  · exact n11463_0_0j10
private theorem n11464_0_0j0 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t0
private theorem n11464_0_0j1 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t1
private theorem n11464_0_0j2 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t2
private theorem n11464_0_0j3 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t3
private theorem n11464_0_0j5 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t5
private theorem n11464_0_0j6 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11464_0_0v (fun _ => activeSpan139) n11464_0_0t6
private theorem n11464_0_0j7 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t7
private theorem n11464_0_0j8 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t8
private theorem n11464_0_0j9 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11464_0_0v (by simp) n11464_0_0t9
private theorem n11464_0_0j4 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11464_valid endpointValue11465_valid endpointPass11464_4
private theorem n11464_0_0j10 : SpanFeatureComponent (atomOwner ⟨11464,by decide⟩) 139 (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11464_valid endpointValue11465_valid endpointPass11464_10
theorem atomReplay11464 : Numerics.SpanFeatureBounds (atomOwner ⟨11464,by decide⟩) (atomSpan ⟨11464,by decide⟩) (atomLeft ⟨11464,by decide⟩) (atomRight ⟨11464,by decide⟩) := by
  have hs : atomSpan ⟨11464,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11464,by decide⟩ = (⟨789914419,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11464,by decide⟩ = (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11464_0_0j0
  · exact n11464_0_0j1
  · exact n11464_0_0j2
  · exact n11464_0_0j3
  · exact n11464_0_0j4
  · exact n11464_0_0j5
  · exact n11464_0_0j6
  · exact n11464_0_0j7
  · exact n11464_0_0j8
  · exact n11464_0_0j9
  · exact n11464_0_0j10
private theorem n11465_0_0j0 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t0
private theorem n11465_0_0j1 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t1
private theorem n11465_0_0j2 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t2
private theorem n11465_0_0j3 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t3
private theorem n11465_0_0j5 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t5
private theorem n11465_0_0j6 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11465_0_0v (fun _ => activeSpan139) n11465_0_0t6
private theorem n11465_0_0j7 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t7
private theorem n11465_0_0j8 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t8
private theorem n11465_0_0j9 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11465_0_0v (by simp) n11465_0_0t9
private theorem n11465_0_0j4 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11465_valid endpointValue11466_valid endpointPass11465_4
private theorem n11465_0_0j10 : SpanFeatureComponent (atomOwner ⟨11465,by decide⟩) 139 (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) (⟨98742067,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11465_valid endpointValue11466_valid endpointPass11465_10
theorem atomReplay11465 : Numerics.SpanFeatureBounds (atomOwner ⟨11465,by decide⟩) (atomSpan ⟨11465,by decide⟩) (atomLeft ⟨11465,by decide⟩) (atomRight ⟨11465,by decide⟩) := by
  have hs : atomSpan ⟨11465,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11465,by decide⟩ = (⟨1170259967,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11465,by decide⟩ = (⟨98742067,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11465_0_0j0
  · exact n11465_0_0j1
  · exact n11465_0_0j2
  · exact n11465_0_0j3
  · exact n11465_0_0j4
  · exact n11465_0_0j5
  · exact n11465_0_0j6
  · exact n11465_0_0j7
  · exact n11465_0_0j8
  · exact n11465_0_0j9
  · exact n11465_0_0j10
private theorem n11466_0_0j0 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t0
private theorem n11466_0_0j1 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t1
private theorem n11466_0_0j2 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t2
private theorem n11466_0_0j3 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t3
private theorem n11466_0_0j5 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t5
private theorem n11466_0_0j6 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11466_0_0v (fun _ => activeSpan139) n11466_0_0t6
private theorem n11466_0_0j7 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t7
private theorem n11466_0_0j8 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t8
private theorem n11466_0_0j9 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11466_0_0v (by simp) n11466_0_0t9
private theorem n11466_0_0j4 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11466_valid endpointValue11467_valid endpointPass11466_4
private theorem n11466_0_0j10 : SpanFeatureComponent (atomOwner ⟨11466,by decide⟩) 139 (⟨98742067,141557760,by decide,by decide⟩ : ℚ) (⟨146288639,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11466_valid endpointValue11467_valid endpointPass11466_10
theorem atomReplay11466 : Numerics.SpanFeatureBounds (atomOwner ⟨11466,by decide⟩) (atomSpan ⟨11466,by decide⟩) (atomLeft ⟨11466,by decide⟩) (atomRight ⟨11466,by decide⟩) := by
  have hs : atomSpan ⟨11466,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11466,by decide⟩ = (⟨98742067,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11466,by decide⟩ = (⟨146288639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11466_0_0j0
  · exact n11466_0_0j1
  · exact n11466_0_0j2
  · exact n11466_0_0j3
  · exact n11466_0_0j4
  · exact n11466_0_0j5
  · exact n11466_0_0j6
  · exact n11466_0_0j7
  · exact n11466_0_0j8
  · exact n11466_0_0j9
  · exact n11466_0_0j10
private theorem n11467_0_0j0 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t0
private theorem n11467_0_0j1 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t1
private theorem n11467_0_0j2 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t2
private theorem n11467_0_0j3 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t3
private theorem n11467_0_0j5 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t5
private theorem n11467_0_0j6 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11467_0_0v (fun _ => activeSpan139) n11467_0_0t6
private theorem n11467_0_0j7 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t7
private theorem n11467_0_0j8 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t8
private theorem n11467_0_0j9 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11467_0_0v (by simp) n11467_0_0t9
private theorem n11467_0_0j4 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11467_valid endpointValue11468_valid endpointPass11467_4
private theorem n11467_0_0j10 : SpanFeatureComponent (atomOwner ⟨11467,by decide⟩) 139 (⟨146288639,209715200,by decide,by decide⟩ : ℚ) (⟨61717247,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11467_valid endpointValue11468_valid endpointPass11467_10
theorem atomReplay11467 : Numerics.SpanFeatureBounds (atomOwner ⟨11467,by decide⟩) (atomSpan ⟨11467,by decide⟩) (atomLeft ⟨11467,by decide⟩) (atomRight ⟨11467,by decide⟩) := by
  have hs : atomSpan ⟨11467,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11467,by decide⟩ = (⟨146288639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11467,by decide⟩ = (⟨61717247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11467_0_0j0
  · exact n11467_0_0j1
  · exact n11467_0_0j2
  · exact n11467_0_0j3
  · exact n11467_0_0j4
  · exact n11467_0_0j5
  · exact n11467_0_0j6
  · exact n11467_0_0j7
  · exact n11467_0_0j8
  · exact n11467_0_0j9
  · exact n11467_0_0j10
private theorem n11468_0_0j0 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t0
private theorem n11468_0_0j1 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t1
private theorem n11468_0_0j2 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t2
private theorem n11468_0_0j3 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t3
private theorem n11468_0_0j5 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t5
private theorem n11468_0_0j6 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11468_0_0v (fun _ => activeSpan139) n11468_0_0t6
private theorem n11468_0_0j7 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t7
private theorem n11468_0_0j8 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t8
private theorem n11468_0_0j9 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11468_0_0v (by simp) n11468_0_0t9
private theorem n11468_0_0j4 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11468_valid endpointValue11469_valid endpointPass11468_4
private theorem n11468_0_0j10 : SpanFeatureComponent (atomOwner ⟨11468,by decide⟩) 139 (⟨61717247,88473600,by decide,by decide⟩ : ℚ) (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11468_valid endpointValue11469_valid endpointPass11468_10
theorem atomReplay11468 : Numerics.SpanFeatureBounds (atomOwner ⟨11468,by decide⟩) (atomSpan ⟨11468,by decide⟩) (atomLeft ⟨11468,by decide⟩) (atomRight ⟨11468,by decide⟩) := by
  have hs : atomSpan ⟨11468,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11468,by decide⟩ = (⟨61717247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11468,by decide⟩ = (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11468_0_0j0
  · exact n11468_0_0j1
  · exact n11468_0_0j2
  · exact n11468_0_0j3
  · exact n11468_0_0j4
  · exact n11468_0_0j5
  · exact n11468_0_0j6
  · exact n11468_0_0j7
  · exact n11468_0_0j8
  · exact n11468_0_0j9
  · exact n11468_0_0j10
private theorem n11469_0_0j0 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t0
private theorem n11469_0_0j1 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t1
private theorem n11469_0_0j2 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t2
private theorem n11469_0_0j3 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t3
private theorem n11469_0_0j5 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t5
private theorem n11469_0_0j6 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11469_0_0v (fun _ => activeSpan139) n11469_0_0t6
private theorem n11469_0_0j7 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t7
private theorem n11469_0_0j8 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t8
private theorem n11469_0_0j9 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11469_0_0v (by simp) n11469_0_0t9
private theorem n11469_0_0j4 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11469_valid endpointValue11470_valid endpointPass11469_4
private theorem n11469_0_0j10 : SpanFeatureComponent (atomOwner ⟨11469,by decide⟩) 139 (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) (⟨3657523,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11469_valid endpointValue11470_valid endpointPass11469_10
theorem atomReplay11469 : Numerics.SpanFeatureBounds (atomOwner ⟨11469,by decide⟩) (atomSpan ⟨11469,by decide⟩) (atomLeft ⟨11469,by decide⟩) (atomRight ⟨11469,by decide⟩) := by
  have hs : atomSpan ⟨11469,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11469,by decide⟩ = (⟨3950014339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11469,by decide⟩ = (⟨3657523,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11469_0_0j0
  · exact n11469_0_0j1
  · exact n11469_0_0j2
  · exact n11469_0_0j3
  · exact n11469_0_0j4
  · exact n11469_0_0j5
  · exact n11469_0_0j6
  · exact n11469_0_0j7
  · exact n11469_0_0j8
  · exact n11469_0_0j9
  · exact n11469_0_0j10
private theorem n11470_0_0j0 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t0
private theorem n11470_0_0j1 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t1
private theorem n11470_0_0j2 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t2
private theorem n11470_0_0j3 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t3
private theorem n11470_0_0j5 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t5
private theorem n11470_0_0j6 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11470_0_0v (fun _ => activeSpan139) n11470_0_0t6
private theorem n11470_0_0j7 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t7
private theorem n11470_0_0j8 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t8
private theorem n11470_0_0j9 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11470_0_0v (by simp) n11470_0_0t9
private theorem n11470_0_0j4 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11470_valid endpointValue11471_valid endpointPass11470_4
private theorem n11470_0_0j10 : SpanFeatureComponent (atomOwner ⟨11470,by decide⟩) 139 (⟨3657523,5242880,by decide,by decide⟩ : ℚ) (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11470_valid endpointValue11471_valid endpointPass11470_10
theorem atomReplay11470 : Numerics.SpanFeatureBounds (atomOwner ⟨11470,by decide⟩) (atomSpan ⟨11470,by decide⟩) (atomLeft ⟨11470,by decide⟩) (atomRight ⟨11470,by decide⟩) := by
  have hs : atomSpan ⟨11470,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11470,by decide⟩ = (⟨3657523,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11470,by decide⟩ = (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11470_0_0j0
  · exact n11470_0_0j1
  · exact n11470_0_0j2
  · exact n11470_0_0j3
  · exact n11470_0_0j4
  · exact n11470_0_0j5
  · exact n11470_0_0j6
  · exact n11470_0_0j7
  · exact n11470_0_0j8
  · exact n11470_0_0j9
  · exact n11470_0_0j10
private theorem n11471_0_0j0 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t0
private theorem n11471_0_0j1 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t1
private theorem n11471_0_0j2 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t2
private theorem n11471_0_0j3 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t3
private theorem n11471_0_0j5 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t5
private theorem n11471_0_0j6 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11471_0_0v (fun _ => activeSpan139) n11471_0_0t6
private theorem n11471_0_0j7 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t7
private theorem n11471_0_0j8 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t8
private theorem n11471_0_0j9 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11471_0_0v (by simp) n11471_0_0t9
private theorem n11471_0_0j4 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11471_valid endpointValue11472_valid endpointPass11471_4
private theorem n11471_0_0j10 : SpanFeatureComponent (atomOwner ⟨11471,by decide⟩) 139 (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) (⟨7715519,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11471_valid endpointValue11472_valid endpointPass11471_10
theorem atomReplay11471 : Numerics.SpanFeatureBounds (atomOwner ⟨11471,by decide⟩) (atomSpan ⟨11471,by decide⟩) (atomLeft ⟨11471,by decide⟩) (atomRight ⟨11471,by decide⟩) := by
  have hs : atomSpan ⟨11471,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11471,by decide⟩ = (⟨790047061,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11471,by decide⟩ = (⟨7715519,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11471_0_0j0
  · exact n11471_0_0j1
  · exact n11471_0_0j2
  · exact n11471_0_0j3
  · exact n11471_0_0j4
  · exact n11471_0_0j5
  · exact n11471_0_0j6
  · exact n11471_0_0j7
  · exact n11471_0_0j8
  · exact n11471_0_0j9
  · exact n11471_0_0j10
private theorem n11472_0_0j0 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t0
private theorem n11472_0_0j1 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t1
private theorem n11472_0_0j2 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t2
private theorem n11472_0_0j3 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t3
private theorem n11472_0_0j5 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t5
private theorem n11472_0_0j6 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11472_0_0v (fun _ => activeSpan139) n11472_0_0t6
private theorem n11472_0_0j7 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t7
private theorem n11472_0_0j8 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t8
private theorem n11472_0_0j9 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11472_0_0v (by simp) n11472_0_0t9
private theorem n11472_0_0j4 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11472_valid endpointValue11473_valid endpointPass11472_4
private theorem n11472_0_0j10 : SpanFeatureComponent (atomOwner ⟨11472,by decide⟩) 139 (⟨7715519,11059200,by decide,by decide⟩ : ℚ) (⟨146313189,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11472_valid endpointValue11473_valid endpointPass11472_10
theorem atomReplay11472 : Numerics.SpanFeatureBounds (atomOwner ⟨11472,by decide⟩) (atomSpan ⟨11472,by decide⟩) (atomLeft ⟨11472,by decide⟩) (atomRight ⟨11472,by decide⟩) := by
  have hs : atomSpan ⟨11472,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11472,by decide⟩ = (⟨7715519,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11472,by decide⟩ = (⟨146313189,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11472_0_0j0
  · exact n11472_0_0j1
  · exact n11472_0_0j2
  · exact n11472_0_0j3
  · exact n11472_0_0j4
  · exact n11472_0_0j5
  · exact n11472_0_0j6
  · exact n11472_0_0j7
  · exact n11472_0_0j8
  · exact n11472_0_0j9
  · exact n11472_0_0j10
private theorem n11473_0_0j0 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t0
private theorem n11473_0_0j1 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t1
private theorem n11473_0_0j2 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t2
private theorem n11473_0_0j3 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t3
private theorem n11473_0_0j5 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t5
private theorem n11473_0_0j6 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11473_0_0v (fun _ => activeSpan139) n11473_0_0t6
private theorem n11473_0_0j7 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t7
private theorem n11473_0_0j8 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t8
private theorem n11473_0_0j9 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11473_0_0v (by simp) n11473_0_0t9
private theorem n11473_0_0j4 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11473_valid endpointValue11474_valid endpointPass11473_4
private theorem n11473_0_0j10 : SpanFeatureComponent (atomOwner ⟨11473,by decide⟩) 139 (⟨146313189,209715200,by decide,by decide⟩ : ℚ) (⟨493820803,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11473_valid endpointValue11474_valid endpointPass11473_10
theorem atomReplay11473 : Numerics.SpanFeatureBounds (atomOwner ⟨11473,by decide⟩) (atomSpan ⟨11473,by decide⟩) (atomLeft ⟨11473,by decide⟩) (atomRight ⟨11473,by decide⟩) := by
  have hs : atomSpan ⟨11473,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11473,by decide⟩ = (⟨146313189,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11473,by decide⟩ = (⟨493820803,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11473_0_0j0
  · exact n11473_0_0j1
  · exact n11473_0_0j2
  · exact n11473_0_0j3
  · exact n11473_0_0j4
  · exact n11473_0_0j5
  · exact n11473_0_0j6
  · exact n11473_0_0j7
  · exact n11473_0_0j8
  · exact n11473_0_0j9
  · exact n11473_0_0j10
private theorem n11474_0_0j0 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t0
private theorem n11474_0_0j1 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t1
private theorem n11474_0_0j2 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t2
private theorem n11474_0_0j3 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t3
private theorem n11474_0_0j5 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t5
private theorem n11474_0_0j6 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11474_0_0v (fun _ => activeSpan139) n11474_0_0t6
private theorem n11474_0_0j7 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t7
private theorem n11474_0_0j8 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t8
private theorem n11474_0_0j9 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11474_0_0v (by simp) n11474_0_0t9
private theorem n11474_0_0j4 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11474_valid endpointValue11475_valid endpointPass11474_4
private theorem n11474_0_0j10 : SpanFeatureComponent (atomOwner ⟨11474,by decide⟩) 139 (⟨493820803,707788800,by decide,by decide⟩ : ℚ) (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11474_valid endpointValue11475_valid endpointPass11474_10
theorem atomReplay11474 : Numerics.SpanFeatureBounds (atomOwner ⟨11474,by decide⟩) (atomSpan ⟨11474,by decide⟩) (atomLeft ⟨11474,by decide⟩) (atomRight ⟨11474,by decide⟩) := by
  have hs : atomSpan ⟨11474,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11474,by decide⟩ = (⟨493820803,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11474,by decide⟩ = (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11474_0_0j0
  · exact n11474_0_0j1
  · exact n11474_0_0j2
  · exact n11474_0_0j3
  · exact n11474_0_0j4
  · exact n11474_0_0j5
  · exact n11474_0_0j6
  · exact n11474_0_0j7
  · exact n11474_0_0j8
  · exact n11474_0_0j9
  · exact n11474_0_0j10
private theorem n11475_0_0j0 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t0
private theorem n11475_0_0j1 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t1
private theorem n11475_0_0j2 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t2
private theorem n11475_0_0j3 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t3
private theorem n11475_0_0j5 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t5
private theorem n11475_0_0j6 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11475_0_0v (fun _ => activeSpan139) n11475_0_0t6
private theorem n11475_0_0j7 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t7
private theorem n11475_0_0j8 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t8
private theorem n11475_0_0j9 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11475_0_0v (by simp) n11475_0_0t9
private theorem n11475_0_0j4 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11475_valid endpointValue11476_valid endpointPass11475_4
private theorem n11475_0_0j10 : SpanFeatureComponent (atomOwner ⟨11475,by decide⟩) 139 (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) (⟨457267,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11475_valid endpointValue11476_valid endpointPass11475_10
theorem atomReplay11475 : Numerics.SpanFeatureBounds (atomOwner ⟨11475,by decide⟩) (atomSpan ⟨11475,by decide⟩) (atomLeft ⟨11475,by decide⟩) (atomRight ⟨11475,by decide⟩) := by
  have hs : atomSpan ⟨11475,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11475,by decide⟩ = (⟨790135337,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11475,by decide⟩ = (⟨457267,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11475_0_0j0
  · exact n11475_0_0j1
  · exact n11475_0_0j2
  · exact n11475_0_0j3
  · exact n11475_0_0j4
  · exact n11475_0_0j5
  · exact n11475_0_0j6
  · exact n11475_0_0j7
  · exact n11475_0_0j8
  · exact n11475_0_0j9
  · exact n11475_0_0j10
private theorem n11476_0_0j0 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t0
private theorem n11476_0_0j1 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t1
private theorem n11476_0_0j2 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t2
private theorem n11476_0_0j3 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t3
private theorem n11476_0_0j5 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t5
private theorem n11476_0_0j6 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11476_0_0v (fun _ => activeSpan139) n11476_0_0t6
private theorem n11476_0_0j7 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t7
private theorem n11476_0_0j8 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t8
private theorem n11476_0_0j9 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11476_0_0v (by simp) n11476_0_0t9
private theorem n11476_0_0j4 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11476_valid endpointValue11477_valid endpointPass11476_4
private theorem n11476_0_0j10 : SpanFeatureComponent (atomOwner ⟨11476,by decide⟩) 139 (⟨457267,655360,by decide,by decide⟩ : ℚ) (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11476_valid endpointValue11477_valid endpointPass11476_10
theorem atomReplay11476 : Numerics.SpanFeatureBounds (atomOwner ⟨11476,by decide⟩) (atomSpan ⟨11476,by decide⟩) (atomLeft ⟨11476,by decide⟩) (atomRight ⟨11476,by decide⟩) := by
  have hs : atomSpan ⟨11476,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11476,by decide⟩ = (⟨457267,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11476,by decide⟩ = (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11476_0_0j0
  · exact n11476_0_0j1
  · exact n11476_0_0j2
  · exact n11476_0_0j3
  · exact n11476_0_0j4
  · exact n11476_0_0j5
  · exact n11476_0_0j6
  · exact n11476_0_0j7
  · exact n11476_0_0j8
  · exact n11476_0_0j9
  · exact n11476_0_0j10
private theorem n11477_0_0j0 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t0
private theorem n11477_0_0j1 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t1
private theorem n11477_0_0j2 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t2
private theorem n11477_0_0j3 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t3
private theorem n11477_0_0j5 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t5
private theorem n11477_0_0j6 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11477_0_0v (fun _ => activeSpan139) n11477_0_0t6
private theorem n11477_0_0j7 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t7
private theorem n11477_0_0j8 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t8
private theorem n11477_0_0j9 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11477_0_0v (by simp) n11477_0_0t9
private theorem n11477_0_0j4 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11477_valid endpointValue11478_valid endpointPass11477_4
private theorem n11477_0_0j10 : SpanFeatureComponent (atomOwner ⟨11477,by decide⟩) 139 (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) (⟨493875881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11477_valid endpointValue11478_valid endpointPass11477_10
theorem atomReplay11477 : Numerics.SpanFeatureBounds (atomOwner ⟨11477,by decide⟩) (atomSpan ⟨11477,by decide⟩) (atomLeft ⟨11477,by decide⟩) (atomRight ⟨11477,by decide⟩) := by
  have hs : atomSpan ⟨11477,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11477,by decide⟩ = (⟨3950897003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11477,by decide⟩ = (⟨493875881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11477_0_0j0
  · exact n11477_0_0j1
  · exact n11477_0_0j2
  · exact n11477_0_0j3
  · exact n11477_0_0j4
  · exact n11477_0_0j5
  · exact n11477_0_0j6
  · exact n11477_0_0j7
  · exact n11477_0_0j8
  · exact n11477_0_0j9
  · exact n11477_0_0j10
private theorem n11478_0_0j0 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t0
private theorem n11478_0_0j1 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t1
private theorem n11478_0_0j2 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t2
private theorem n11478_0_0j3 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t3
private theorem n11478_0_0j5 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t5
private theorem n11478_0_0j6 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11478_0_0v (fun _ => activeSpan139) n11478_0_0t6
private theorem n11478_0_0j7 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t7
private theorem n11478_0_0j8 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t8
private theorem n11478_0_0j9 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11478_0_0v (by simp) n11478_0_0t9
private theorem n11478_0_0j4 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11478_valid endpointValue11479_valid endpointPass11478_4
private theorem n11478_0_0j10 : SpanFeatureComponent (atomOwner ⟨11478,by decide⟩) 139 (⟨493875881,707788800,by decide,by decide⟩ : ℚ) (⟨146337667,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11478_valid endpointValue11479_valid endpointPass11478_10
theorem atomReplay11478 : Numerics.SpanFeatureBounds (atomOwner ⟨11478,by decide⟩) (atomSpan ⟨11478,by decide⟩) (atomLeft ⟨11478,by decide⟩) (atomRight ⟨11478,by decide⟩) := by
  have hs : atomSpan ⟨11478,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11478,by decide⟩ = (⟨493875881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11478,by decide⟩ = (⟨146337667,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11478_0_0j0
  · exact n11478_0_0j1
  · exact n11478_0_0j2
  · exact n11478_0_0j3
  · exact n11478_0_0j4
  · exact n11478_0_0j5
  · exact n11478_0_0j6
  · exact n11478_0_0j7
  · exact n11478_0_0j8
  · exact n11478_0_0j9
  · exact n11478_0_0j10
private theorem n11479_0_0j0 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t0
private theorem n11479_0_0j1 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t1
private theorem n11479_0_0j2 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t2
private theorem n11479_0_0j3 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t3
private theorem n11479_0_0j5 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t5
private theorem n11479_0_0j6 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11479_0_0v (fun _ => activeSpan139) n11479_0_0t6
private theorem n11479_0_0j7 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t7
private theorem n11479_0_0j8 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t8
private theorem n11479_0_0j9 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11479_0_0v (by simp) n11479_0_0t9
private theorem n11479_0_0j4 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11479_valid endpointValue11480_valid endpointPass11479_4
private theorem n11479_0_0j10 : SpanFeatureComponent (atomOwner ⟨11479,by decide⟩) 139 (⟨146337667,209715200,by decide,by decide⟩ : ℚ) (⟨192931,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11479_valid endpointValue11480_valid endpointPass11479_10
theorem atomReplay11479 : Numerics.SpanFeatureBounds (atomOwner ⟨11479,by decide⟩) (atomSpan ⟨11479,by decide⟩) (atomLeft ⟨11479,by decide⟩) (atomRight ⟨11479,by decide⟩) := by
  have hs : atomSpan ⟨11479,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11479,by decide⟩ = (⟨146337667,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11479,by decide⟩ = (⟨192931,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11479_0_0j0
  · exact n11479_0_0j1
  · exact n11479_0_0j2
  · exact n11479_0_0j3
  · exact n11479_0_0j4
  · exact n11479_0_0j5
  · exact n11479_0_0j6
  · exact n11479_0_0j7
  · exact n11479_0_0j8
  · exact n11479_0_0j9
  · exact n11479_0_0j10
private theorem n11480_0_0j0 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t0
private theorem n11480_0_0j1 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t1
private theorem n11480_0_0j2 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t2
private theorem n11480_0_0j3 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t3
private theorem n11480_0_0j5 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t5
private theorem n11480_0_0j6 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11480_0_0v (fun _ => activeSpan139) n11480_0_0t6
private theorem n11480_0_0j7 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t7
private theorem n11480_0_0j8 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t8
private theorem n11480_0_0j9 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11480_0_0v (by simp) n11480_0_0t9
private theorem n11480_0_0j4 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11480_valid endpointValue11481_valid endpointPass11480_4
private theorem n11480_0_0j10 : SpanFeatureComponent (atomOwner ⟨11480,by decide⟩) 139 (⟨192931,276480,by decide,by decide⟩ : ℚ) (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11480_valid endpointValue11481_valid endpointPass11480_10
theorem atomReplay11480 : Numerics.SpanFeatureBounds (atomOwner ⟨11480,by decide⟩) (atomSpan ⟨11480,by decide⟩) (atomLeft ⟨11480,by decide⟩) (atomRight ⟨11480,by decide⟩) := by
  have hs : atomSpan ⟨11480,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11480,by decide⟩ = (⟨192931,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11480,by decide⟩ = (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11480_0_0j0
  · exact n11480_0_0j1
  · exact n11480_0_0j2
  · exact n11480_0_0j3
  · exact n11480_0_0j4
  · exact n11480_0_0j5
  · exact n11480_0_0j6
  · exact n11480_0_0j7
  · exact n11480_0_0j8
  · exact n11480_0_0j9
  · exact n11480_0_0j10
private theorem n11481_0_0j0 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t0
private theorem n11481_0_0j1 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t1
private theorem n11481_0_0j2 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t2
private theorem n11481_0_0j3 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t3
private theorem n11481_0_0j5 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t5
private theorem n11481_0_0j6 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11481_0_0v (fun _ => activeSpan139) n11481_0_0t6
private theorem n11481_0_0j7 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t7
private theorem n11481_0_0j8 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t8
private theorem n11481_0_0j9 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11481_0_0v (by simp) n11481_0_0t9
private theorem n11481_0_0j4 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11481_valid endpointValue11482_valid endpointPass11481_4
private theorem n11481_0_0j10 : SpanFeatureComponent (atomOwner ⟨11481,by decide⟩) 139 (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) (⟨18293733,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11481_valid endpointValue11482_valid endpointPass11481_10
theorem atomReplay11481 : Numerics.SpanFeatureBounds (atomOwner ⟨11481,by decide⟩) (atomSpan ⟨11481,by decide⟩) (atomLeft ⟨11481,by decide⟩) (atomRight ⟨11481,by decide⟩) := by
  have hs : atomSpan ⟨11481,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11481,by decide⟩ = (⟨790267331,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11481,by decide⟩ = (⟨18293733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11481_0_0j0
  · exact n11481_0_0j1
  · exact n11481_0_0j2
  · exact n11481_0_0j3
  · exact n11481_0_0j4
  · exact n11481_0_0j5
  · exact n11481_0_0j6
  · exact n11481_0_0j7
  · exact n11481_0_0j8
  · exact n11481_0_0j9
  · exact n11481_0_0j10
private theorem n11482_0_0j0 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t0
private theorem n11482_0_0j1 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t1
private theorem n11482_0_0j2 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t2
private theorem n11482_0_0j3 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t3
private theorem n11482_0_0j5 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t5
private theorem n11482_0_0j6 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11482_0_0v (fun _ => activeSpan139) n11482_0_0t6
private theorem n11482_0_0j7 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t7
private theorem n11482_0_0j8 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t8
private theorem n11482_0_0j9 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11482_0_0v (by simp) n11482_0_0t9
private theorem n11482_0_0j4 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11482_valid endpointValue11483_valid endpointPass11482_4
private theorem n11482_0_0j10 : SpanFeatureComponent (atomOwner ⟨11482,by decide⟩) 139 (⟨18293733,26214400,by decide,by decide⟩ : ℚ) (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11482_valid endpointValue11483_valid endpointPass11482_10
theorem atomReplay11482 : Numerics.SpanFeatureBounds (atomOwner ⟨11482,by decide⟩) (atomSpan ⟨11482,by decide⟩) (atomLeft ⟨11482,by decide⟩) (atomRight ⟨11482,by decide⟩) := by
  have hs : atomSpan ⟨11482,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11482,by decide⟩ = (⟨18293733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11482,by decide⟩ = (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11482_0_0j0
  · exact n11482_0_0j1
  · exact n11482_0_0j2
  · exact n11482_0_0j3
  · exact n11482_0_0j4
  · exact n11482_0_0j5
  · exact n11482_0_0j6
  · exact n11482_0_0j7
  · exact n11482_0_0j8
  · exact n11482_0_0j9
  · exact n11482_0_0j10
private theorem n11483_0_0j0 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t0
private theorem n11483_0_0j1 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t1
private theorem n11483_0_0j2 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t2
private theorem n11483_0_0j3 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t3
private theorem n11483_0_0j5 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t5
private theorem n11483_0_0j6 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11483_0_0v (fun _ => activeSpan139) n11483_0_0t6
private theorem n11483_0_0j7 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t7
private theorem n11483_0_0j8 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t8
private theorem n11483_0_0j9 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11483_0_0v (by simp) n11483_0_0t9
private theorem n11483_0_0j4 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11483_valid endpointValue11484_valid endpointPass11483_4
private theorem n11483_0_0j10 : SpanFeatureComponent (atomOwner ⟨11483,by decide⟩) 139 (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) (⟨61744771,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11483_valid endpointValue11484_valid endpointPass11483_10
theorem atomReplay11483 : Numerics.SpanFeatureBounds (atomOwner ⟨11483,by decide⟩) (atomSpan ⟨11483,by decide⟩) (atomLeft ⟨11483,by decide⟩) (atomRight ⟨11483,by decide⟩) := by
  have hs : atomSpan ⟨11483,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11483,by decide⟩ = (⟨3951555893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11483,by decide⟩ = (⟨61744771,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11483_0_0j0
  · exact n11483_0_0j1
  · exact n11483_0_0j2
  · exact n11483_0_0j3
  · exact n11483_0_0j4
  · exact n11483_0_0j5
  · exact n11483_0_0j6
  · exact n11483_0_0j7
  · exact n11483_0_0j8
  · exact n11483_0_0j9
  · exact n11483_0_0j10
private theorem n11484_0_0j0 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t0
private theorem n11484_0_0j1 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t1
private theorem n11484_0_0j2 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t2
private theorem n11484_0_0j3 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t3
private theorem n11484_0_0j5 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t5
private theorem n11484_0_0j6 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11484_0_0v (fun _ => activeSpan139) n11484_0_0t6
private theorem n11484_0_0j7 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t7
private theorem n11484_0_0j8 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t8
private theorem n11484_0_0j9 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11484_0_0v (by simp) n11484_0_0t9
private theorem n11484_0_0j4 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11484_valid endpointValue11485_valid endpointPass11484_4
private theorem n11484_0_0j10 : SpanFeatureComponent (atomOwner ⟨11484,by decide⟩) 139 (⟨61744771,88473600,by decide,by decide⟩ : ℚ) (⟨5854481,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11484_valid endpointValue11485_valid endpointPass11484_10
theorem atomReplay11484 : Numerics.SpanFeatureBounds (atomOwner ⟨11484,by decide⟩) (atomSpan ⟨11484,by decide⟩) (atomLeft ⟨11484,by decide⟩) (atomRight ⟨11484,by decide⟩) := by
  have hs : atomSpan ⟨11484,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11484,by decide⟩ = (⟨61744771,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11484,by decide⟩ = (⟨5854481,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11484_0_0j0
  · exact n11484_0_0j1
  · exact n11484_0_0j2
  · exact n11484_0_0j3
  · exact n11484_0_0j4
  · exact n11484_0_0j5
  · exact n11484_0_0j6
  · exact n11484_0_0j7
  · exact n11484_0_0j8
  · exact n11484_0_0j9
  · exact n11484_0_0j10
private theorem n11485_0_0j0 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t0
private theorem n11485_0_0j1 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t1
private theorem n11485_0_0j2 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t2
private theorem n11485_0_0j3 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t3
private theorem n11485_0_0j5 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t5
private theorem n11485_0_0j6 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11485_0_0v (fun _ => activeSpan139) n11485_0_0t6
private theorem n11485_0_0j7 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t7
private theorem n11485_0_0j8 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t8
private theorem n11485_0_0j9 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11485_0_0v (by simp) n11485_0_0t9
private theorem n11485_0_0j4 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11485_valid endpointValue11486_valid endpointPass11485_4
private theorem n11485_0_0j10 : SpanFeatureComponent (atomOwner ⟨11485,by decide⟩) 139 (⟨5854481,8388608,by decide,by decide⟩ : ℚ) (⟨98797097,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11485_valid endpointValue11486_valid endpointPass11485_10
theorem atomReplay11485 : Numerics.SpanFeatureBounds (atomOwner ⟨11485,by decide⟩) (atomSpan ⟨11485,by decide⟩) (atomLeft ⟨11485,by decide⟩) (atomRight ⟨11485,by decide⟩) := by
  have hs : atomSpan ⟨11485,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11485,by decide⟩ = (⟨5854481,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11485,by decide⟩ = (⟨98797097,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11485_0_0j0
  · exact n11485_0_0j1
  · exact n11485_0_0j2
  · exact n11485_0_0j3
  · exact n11485_0_0j4
  · exact n11485_0_0j5
  · exact n11485_0_0j6
  · exact n11485_0_0j7
  · exact n11485_0_0j8
  · exact n11485_0_0j9
  · exact n11485_0_0j10
private theorem n11486_0_0j0 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t0
private theorem n11486_0_0j1 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t1
private theorem n11486_0_0j2 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t2
private theorem n11486_0_0j3 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t3
private theorem n11486_0_0j5 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t5
private theorem n11486_0_0j6 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11486_0_0v (fun _ => activeSpan139) n11486_0_0t6
private theorem n11486_0_0j7 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t7
private theorem n11486_0_0j8 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t8
private theorem n11486_0_0j9 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11486_0_0v (by simp) n11486_0_0t9
private theorem n11486_0_0j4 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11486_valid endpointValue11487_valid endpointPass11486_4
private theorem n11486_0_0j10 : SpanFeatureComponent (atomOwner ⟨11486,by decide⟩) 139 (⟨98797097,141557760,by decide,by decide⟩ : ℚ) (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11486_valid endpointValue11487_valid endpointPass11486_10
theorem atomReplay11486 : Numerics.SpanFeatureBounds (atomOwner ⟨11486,by decide⟩) (atomSpan ⟨11486,by decide⟩) (atomLeft ⟨11486,by decide⟩) (atomRight ⟨11486,by decide⟩) := by
  have hs : atomSpan ⟨11486,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11486,by decide⟩ = (⟨98797097,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11486,by decide⟩ = (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11486_0_0j0
  · exact n11486_0_0j1
  · exact n11486_0_0j2
  · exact n11486_0_0j3
  · exact n11486_0_0j4
  · exact n11486_0_0j5
  · exact n11486_0_0j6
  · exact n11486_0_0j7
  · exact n11486_0_0j8
  · exact n11486_0_0j9
  · exact n11486_0_0j10
private theorem n11487_0_0j0 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t0
private theorem n11487_0_0j1 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t1
private theorem n11487_0_0j2 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t2
private theorem n11487_0_0j3 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t3
private theorem n11487_0_0j5 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t5
private theorem n11487_0_0j6 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11487_0_0v (fun _ => activeSpan139) n11487_0_0t6
private theorem n11487_0_0j7 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t7
private theorem n11487_0_0j8 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t8
private theorem n11487_0_0j9 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11487_0_0v (by simp) n11487_0_0t9
private theorem n11487_0_0j4 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11487_valid endpointValue11488_valid endpointPass11487_4
private theorem n11487_0_0j10 : SpanFeatureComponent (atomOwner ⟨11487,by decide⟩) 139 (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) (⟨285887,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11487_valid endpointValue11488_valid endpointPass11487_10
theorem atomReplay11487 : Numerics.SpanFeatureBounds (atomOwner ⟨11487,by decide⟩) (atomSpan ⟨11487,by decide⟩) (atomLeft ⟨11487,by decide⟩) (atomRight ⟨11487,by decide⟩) := by
  have hs : atomSpan ⟨11487,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11487,by decide⟩ = (⟨3951992953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11487,by decide⟩ = (⟨285887,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11487_0_0j0
  · exact n11487_0_0j1
  · exact n11487_0_0j2
  · exact n11487_0_0j3
  · exact n11487_0_0j4
  · exact n11487_0_0j5
  · exact n11487_0_0j6
  · exact n11487_0_0j7
  · exact n11487_0_0j8
  · exact n11487_0_0j9
  · exact n11487_0_0j10

theorem replayPart358 : CoversIndices AtomReplayed 11456 11488 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11456 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11456
  · intro h
    exact atomReplay11457
  · intro h
    exact atomReplay11458
  · intro h
    exact atomReplay11459
  · intro h
    exact atomReplay11460
  · intro h
    exact atomReplay11461
  · intro h
    exact atomReplay11462
  · intro h
    exact atomReplay11463
  · intro h
    exact atomReplay11464
  · intro h
    exact atomReplay11465
  · intro h
    exact atomReplay11466
  · intro h
    exact atomReplay11467
  · intro h
    exact atomReplay11468
  · intro h
    exact atomReplay11469
  · intro h
    exact atomReplay11470
  · intro h
    exact atomReplay11471
  · intro h
    exact atomReplay11472
  · intro h
    exact atomReplay11473
  · intro h
    exact atomReplay11474
  · intro h
    exact atomReplay11475
  · intro h
    exact atomReplay11476
  · intro h
    exact atomReplay11477
  · intro h
    exact atomReplay11478
  · intro h
    exact atomReplay11479
  · intro h
    exact atomReplay11480
  · intro h
    exact atomReplay11481
  · intro h
    exact atomReplay11482
  · intro h
    exact atomReplay11483
  · intro h
    exact atomReplay11484
  · intro h
    exact atomReplay11485
  · intro h
    exact atomReplay11486
  · intro h
    exact atomReplay11487
end Frankl.CertificateFeature
